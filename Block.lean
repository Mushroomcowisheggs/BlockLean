import Lean

/-!
# Block — Block-style Dialect Adapter for Lean 4

Replaces layout-sensitive syntax with explicit `{ }` blocks and `;` separators.
No keyword suffixes are required: block forms such as `match ... with { ... }`
coexist with native Lean syntax via longest-match parsing.

Usage: `import Block`.

Supported constructs:
* `module { c1; c2; ... };`           top-level command block (bare `{ ... }` also accepted)
* `namespace N { ... }`               namespace block (same for `section`)
* `mutual { ... }`                    mutual recursion block
* `match e with { p => e; ... }`      match alternatives
* `fun { p => e; ... }`               anonymous function alternatives
* `by { t1; t2; ... }`                tactic block
* `{ t1; t2; ... }`                   focused tactic block (for `· { ... }`, `| c => { ... }`, bare `{ ... }`)
* `case / case' / next ... => { ... }` case/next tactic blocks
* `all_goals / any_goals / focus / try / repeat { ... }` tactic combinator blocks
* `conv ... => { c1; c2; ... }`       conv tactic block (via `{ ... } : conv`)
* `calc { a = b := h1; _ = c := h2; }` calc block (both tactic and term)
* `{ x := v; y := w; }`               semicolon-separated struct instance
* `structure S where { x : T; ...; }` structure fields (single-field requires trailing `;`)
* `{ let x := e; ...; body; }`        local `let` / `have` binding block
-/

section BlockDialect

open Lean Elab Command

private initialize blockScopeStack : IO.Ref (List (Option Name)) ← IO.mkRef []

-- Match `module {` via `ident` so `module` is never reserved as a keyword in terms/binders.
elab kw:ident "{" : command => do
  if kw.getId == `module then
    if (← get).scopes.length <= 1 then
      blockScopeStack.set [none]
    else
      blockScopeStack.modify (none :: ·)
    elabCommand (← `(command| section))
  else
    throwUnsupportedSyntax

elab "namespace " ns:ident " {" : command => do
  blockScopeStack.modify (some ns.getId :: ·)
  elabCommand (← `(command| namespace $ns))

elab "section " ns:ident " {" : command => do
  blockScopeStack.modify (some ns.getId :: ·)
  elabCommand (← `(command| section $ns))

elab "section " "{" : command => do
  blockScopeStack.modify (none :: ·)
  elabCommand (← `(command| section))

elab "noncomputable " "section " ns:ident " {" : command => do
  blockScopeStack.modify (some ns.getId :: ·)
  elabCommand (← `(command| noncomputable section $ns))

elab "noncomputable " "section " "{" : command => do
  blockScopeStack.modify (none :: ·)
  elabCommand (← `(command| noncomputable section))

elab "}" : command => do
  let top? ← blockScopeStack.modifyGet fun
    | x :: xs => (some x, xs)
    | [] => (none, [])
  match top? with
  | some (some nm) =>
    let id := mkIdent nm
    elabCommand (← `(command| end $id))
  | some none =>
    elabCommand (← `(command| end))
  | none =>
    let scope := (← get).scopes.head!
    if scope.header.isEmpty then
      elabCommand (← `(command| end))
    else
      let id := mkIdent scope.header.toName
      elabCommand (← `(command| end $id))

elab ";" : command => pure ()

syntax (name := blockMutual) (priority := 2000) "mutual " "{" sepBy(Lean.Parser.Command.declaration, ";", "; ", allowTrailingSep) "}" : command
macro_rules (kind := blockMutual)
  | `(command| mutual { $[$cmds:declaration];* }) =>
    `(command| mutual $[$cmds:declaration]* end)

-- Generalized `structure` / `class` with optional doc, attributes, visibility, noncomputable,
-- parameters, `extends`, defaults/binders in fields, and `deriving`.
-- Single-field structures must end with `;` so `{ x : T }` retains native implicit-field syntax.
declare_syntax_cat blockStructField
syntax Lean.Parser.Command.structExplicitBinder : blockStructField
syntax Lean.Parser.Command.structImplicitBinder : blockStructField
syntax Lean.Parser.Command.structInstBinder : blockStructField
syntax Lean.Parser.Command.structSimpleBinder : blockStructField

syntax (name := blockStructCmd) (priority := 500)
  (docComment)? (Lean.Parser.Term.attributes)?
  (Lean.Parser.Command.visibility)?
  (Lean.Parser.Command.noncomputable)?
  (Lean.Parser.Command.structureTk <|> Lean.Parser.Command.classTk)
  Lean.Parser.Command.declId
  Lean.Parser.Command.optDeclSig
  (Lean.Parser.Command.extends)?
  " where " "{" sepBy1(blockStructField, ";", "; ", allowTrailingSep) "}"
  Lean.Parser.Command.optDeriving : command

@[command_elab blockStructCmd] def elabBlockStructCmd : CommandElab := fun stx => do
  let mods := Syntax.node .none ``Lean.Parser.Command.declModifiers #[
    stx[0], stx[1], stx[2], stx[3],
    Syntax.node .none `null #[],
    Syntax.node .none `null #[],
    Syntax.node .none `null #[]
  ]
  let rawFields := stx[10].getSepArgs.map fun f => f[0]
  let structFields := Syntax.node .none ``Lean.Parser.Command.structFields #[Syntax.node .none `null rawFields]
  let ctor := Syntax.node .none `null #[stx[8], Syntax.node .none `null #[], structFields]
  let st := Syntax.node .none ``Lean.Parser.Command.structure #[stx[4], stx[5], stx[6], stx[7], ctor, stx[12]]
  elabCommand (Syntax.node .none ``Lean.Parser.Command.declaration #[mods, st])

syntax:lead (name := blockBy) (priority := 2000) "by " "{" withoutPosition(sepBy(tactic, ";", "; ", allowTrailingSep)) "}" : term
macro_rules (kind := blockBy)
  | `(by { $[$ts:tactic];* }) => `(by $[$ts:tactic];*)

syntax (name := blockTacticFocus) (priority := 2000) "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockTacticFocus)
  | `(tactic| { $[$ts:tactic];* }) => `(tactic| focus ($[$ts:tactic];*))

-- Layout-free parenthesized tactic sequence (no column alignment checks inside `(...)`).
syntax (name := blockParenTactic) (priority := 2000) "(" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) ")" : tactic
macro_rules (kind := blockParenTactic)
  | `(tactic| ($[$ts:tactic];*)) => do
    let mut seqArr : Array Syntax := #[]
    for i in [0:ts.size] do
      if i > 0 then seqArr := seqArr.push (mkAtom ";")
      seqArr := seqArr.push ts[i]!.raw
    let seq1 := Syntax.node .none ``Lean.Parser.Tactic.tacticSeq1Indented #[Syntax.node .none `null seqArr]
    let seq := Syntax.node .none ``Lean.Parser.Tactic.tacticSeq #[seq1]
    return Syntax.node .none ``Lean.Parser.Tactic.paren #[mkAtom "(", seq, mkAtom ")"]

syntax (name := blockCdot) (priority := 2000) "· " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockCdot)
  | `(tactic| · { $[$ts:tactic];* }) => `(tactic| focus ($[$ts:tactic];*))

syntax (name := blockCase) (priority := 2000) "case " sepBy1(Lean.Parser.Tactic.caseArg, " | ") " => " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockCase)
  | `(tactic| case $[$args]|* => { $[$ts:tactic];* }) => `(tactic| case $[$args]|* => ($[$ts:tactic];*))

syntax (name := blockCase') (priority := 2000) "case' " sepBy1(Lean.Parser.Tactic.caseArg, " | ") " => " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockCase')
  | `(tactic| case' $[$args]|* => { $[$ts:tactic];* }) => `(tactic| case' $[$args]|* => ($[$ts:tactic];*))

syntax (name := blockNext) (priority := 2000) "next " Lean.binderIdent* " => " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockNext)
  | `(tactic| next $[$xs]* => { $[$ts:tactic];* }) => `(tactic| next $[$xs]* => ($[$ts:tactic];*))

syntax (name := blockAllGoals) (priority := 2000) "all_goals " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockAllGoals)
  | `(tactic| all_goals { $[$ts:tactic];* }) => `(tactic| all_goals ($[$ts:tactic];*))

syntax (name := blockAnyGoals) (priority := 2000) "any_goals " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockAnyGoals)
  | `(tactic| any_goals { $[$ts:tactic];* }) => `(tactic| any_goals ($[$ts:tactic];*))

syntax (name := blockFocus) (priority := 2000) "focus " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockFocus)
  | `(tactic| focus { $[$ts:tactic];* }) => `(tactic| focus ($[$ts:tactic];*))

syntax (name := blockTry) (priority := 2000) "try " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockTry)
  | `(tactic| try { $[$ts:tactic];* }) => `(tactic| try ($[$ts:tactic];*))

syntax (name := blockRepeat) (priority := 2000) "repeat " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockRepeat)
  | `(tactic| repeat { $[$ts:tactic];* }) => `(tactic| repeat ($[$ts:tactic];*))

syntax (name := blockClassical) (priority := 2000) "classical " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockClassical)
  | `(tactic| classical { $[$ts:tactic];* }) => `(tactic| classical ($[$ts:tactic];*))

syntax (name := blockIterate) (priority := 2000) "iterate " (num)? "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockIterate)
  | `(tactic| iterate $[$n:num]? { $[$ts:tactic];* }) => `(tactic| iterate $[$n]? ($[$ts:tactic];*))

syntax (name := blockOpenTactic) (priority := 2000) "open " Lean.Parser.Command.openDecl " in " "{" withoutPosition(sepBy1(tactic, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockOpenTactic)
  | `(tactic| open $d:openDecl in { $[$ts:tactic];* }) => `(tactic| open $d:openDecl in ($[$ts:tactic];*))

syntax (name := blockConvBlock) (priority := 2000) "{" withoutPosition(sepBy1(conv, ";", "; ", allowTrailingSep)) "}" : conv
macro_rules (kind := blockConvBlock)
  | `(conv| { $[$cs:conv];* }) => `(conv| ($[$cs:conv];*))

declare_syntax_cat blockCalcStep
syntax term (" := " term)? : blockCalcStep

private def buildBlockCalcSteps (steps : Array (TSyntax `blockCalcStep)) : MacroM Syntax := do
  if steps.isEmpty then Macro.throwUnsupported
  let firstRaw := steps[0]!.raw
  let firstStx := Syntax.node .none ``Lean.calcFirstStep #[firstRaw[0], firstRaw[1]]
  let mut restArr : Array Syntax := #[]
  for s in steps[1:] do
    let r := s.raw
    if r[1].getArgs.size == 2 then
      restArr := restArr.push (Syntax.node .none ``Lean.calcStep #[r[0], r[1][0], r[1][1]])
    else
      Macro.throwErrorAt s "expected `:= <proof>` in calc step"
  return Syntax.node .none ``Lean.calcSteps #[firstStx, Syntax.node .none `null restArr]

syntax (name := blockCalcTactic) (priority := 2000) "calc " "{" withoutPosition(sepBy1(blockCalcStep, ";", "; ", allowTrailingSep)) "}" : tactic
macro_rules (kind := blockCalcTactic)
  | `(tactic| calc { $[$steps:blockCalcStep];* }) => do
    return Syntax.node .none ``Lean.calcTactic #[mkAtom "calc", ← buildBlockCalcSteps steps]

syntax:lead (name := blockCalcTerm) (priority := 2000) "calc " "{" withoutPosition(sepBy1(blockCalcStep, ";", "; ", allowTrailingSep)) "}" : term
macro_rules (kind := blockCalcTerm)
  | `(term| calc { $[$steps:blockCalcStep];* }) => do
    return Syntax.node .none ``Lean.calc #[mkAtom "calc", ← buildBlockCalcSteps steps]

-- Generalized semicolon struct literal (supports `with`, dotted fields, parameterized fields,
-- and shorthand identifiers; requires at least one `;` so `{ x }` retains native/set syntax).
declare_syntax_cat blockStructInstItem
syntax (priority := 1000) Lean.Parser.Term.structInstField : blockStructInstItem
syntax (priority := 500) ident : blockStructInstItem

syntax (name := semiStructLit) (priority := 2000)
  "{" withoutPosition((atomic(sepBy1(term, ",") " with "))? blockStructInstItem "; " sepBy(blockStructInstItem, ";", "; ", allowTrailingSep)) "}" : term

macro_rules (kind := semiStructLit)
  | `({ $[$[$srcs],* with]? $f:blockStructInstItem ; $[$fs:blockStructInstItem];* }) => do
    let toField (item : TSyntax `blockStructInstItem) : MacroM Syntax := do
      let inner := item.raw[0]
      if inner.isIdent then
        let id : Ident := ⟨inner⟩
        let stx ← `({ $id:ident := $id:ident })
        return stx.raw[2][0][0]
      else
        return inner
    let allRaw ← (#[f] ++ fs).mapM toField
    let mut sepArr : Array Syntax := #[]
    for i in [0:allRaw.size] do
      if i > 0 then sepArr := sepArr.push (mkAtom ",")
      sepArr := sepArr.push allRaw[i]!
    let fieldsNode := Syntax.node .none ``Lean.Parser.Term.structInstFields #[Syntax.node .none `null sepArr]
    let srcNode := match srcs with
      | some ss => Id.run do
        let mut sArr : Array Syntax := #[]
        for i in [0:ss.size] do
          if i > 0 then sArr := sArr.push (mkAtom ",")
          sArr := sArr.push ss[i]!.raw
        return Syntax.node .none `null #[Syntax.node .none `null sArr, mkAtom "with"]
      | none => Syntax.node .none `null #[]
    return Syntax.node .none ``Lean.Parser.Term.structInst #[
      mkAtom "{", srcNode, fieldsNode,
      Syntax.node .none `null #[],
      Syntax.node .none `null #[],
      mkAtom "}"
    ]

syntax "match " term " with " "{" withoutPosition(sepBy(term " => " term, ";", "; ", allowTrailingSep)) "}" : term
macro_rules
  | `(match $e with { $[$ps => $es];* }) => `(match ($e) with $[| $ps => $es]*)

syntax "fun " "{" withoutPosition(sepBy(term " => " term, ";", "; ", allowTrailingSep)) "}" : term
macro_rules
  | `(fun { $[$ps => $es];* }) => `(fun $[| $ps => $es]*)

syntax (name := blockLetBlock) (priority := 2000) "{" withoutPosition("let " letDecl "; " term ";"?) "}" : term
macro_rules (kind := blockLetBlock)
  | `({ let $d:letDecl ; $body:term $[;]? }) => `(let $d:letDecl ; $body)

syntax (name := blockHaveBlock) (priority := 2000) "{" withoutPosition("have " letDecl "; " term ";"?) "}" : term
macro_rules (kind := blockHaveBlock)
  | `({ have $d:letDecl ; $body:term $[;]? }) => `(have $d:letDecl ; $body)

end BlockDialect
