import Lean

/-!
# blocknorm — One-shot Normalizer: Standard Lean → Block Dialect

Usage:
    lean --run blocknorm.lean <input.lean> [output.lean]

Parses the input file into a syntax tree and performs insertion-only text
rewriting at token boundaries (plus a few keyword replacements), preserving
original text and comments byte-for-byte.
-/

open Lean

structure Edit where
  pos  : String.Pos.Raw
  stop : String.Pos.Raw
  text : String
  prio : Int := 0
  deriving Inhabited

abbrev R := Array Edit × Array String

def ins (p : String.Pos.Raw) (t : String) (prio : Int := 0) : Edit := ⟨p, p, t, prio⟩
def rep (p q : String.Pos.Raw) (t : String) (prio : Int := 0) : Edit := ⟨p, q, t, prio⟩
def emit (e : Edit) : R := (#[e], #[])
def emitAll (es : Array Edit) : R := (es, #[])
def warn (w : String) : R := (#[], #[w])
def pureR : R := (#[], #[])

instance : Append R where
  append a b := (a.1 ++ b.1, a.2 ++ b.2)

def concatR (rs : Array R) : R := rs.foldl (init := pureR) (· ++ ·)

def posStr (src : String) (p : String.Pos.Raw) : String :=
  let parts := ((src.toRawSubstring.extract 0 p).toString).splitOn "\n"
  s!"{parts.length}:{(parts.getLastD "").length + 1}"

def kindStr (s : Syntax) : String := s.getKind.toString
def isNullKind (s : Syntax) : Bool := s.isOfKind `null
def emptySlot (s : Syntax) : Bool := isNullKind s && s.getArgs.isEmpty
def atomVal (s : Syntax) : String := match s with | .atom _ v => v | _ => ""

def itemChildren (args : Array Syntax) : Array Syntax :=
  args.filter fun a => !isNullKind a && !a.isAtom

/-- Check whether the whitespace/comment gap `[lo, hi)` already contains `;`. -/
def gapHasSemi (src : String) (lo hi : String.Pos.Raw) : Bool :=
  let cs := ((src.toRawSubstring.extract lo hi).toString).toList
  let rec go (cs : List Char) (inLine inBlock : Bool) : Bool :=
    match cs with
    | [] => false
    | '-' :: '-' :: rest => if inBlock then go rest inLine inBlock else go rest true inBlock
    | '/' :: '-' :: rest => if inLine || inBlock then go rest inLine inBlock else go rest inLine true
    | '-' :: '/' :: rest => if inBlock then go rest inLine false else go rest inLine inBlock
    | '\n' :: rest => if inBlock then go rest inLine inBlock else go rest false inBlock
    | ';' :: rest => if inLine || inBlock then go rest inLine inBlock else true
    | _ :: rest => go rest inLine inBlock
  go cs false false

def doTrailingSep (it : Syntax) : Bool :=
  it.getArgs.size ≥ 2 && !emptySlot it.getArgs[1]!

def noTrailingSep : Syntax → Bool := fun _ => false

def sepEdits (src : String) (trailingSep? : Syntax → Bool) (items : Array Syntax) : R := Id.run do
  let mut r : R := pureR
  for h in [1:items.size] do
    let prev := items[h-1]!
    let cur := items[h]!
    let lo := prev.getTailPos?.getD 0
    let hi := cur.getPos?.getD 0
    unless trailingSep? prev || gapHasSemi src lo hi do
      r := r ++ emit (ins lo ";" 1)
  r

def wrapEdits (kwTail? : Option String.Pos.Raw) (seq : Syntax) : Array Edit :=
  let openAt := kwTail?.getD (seq.getPos?.getD 0)
  let closeAt := seq.getTailPos?.getD 0
  #[ins openAt " {" (-1), ins closeAt " }" (-1)]

/-- Rewrite `matchAlts` from `|` separators to `;` (dropping the leading `|`). -/
def altEdits (alts : Syntax) : Option (Array Edit) := Id.run do
  let items := alts[0].getArgs
  let simple := items.all fun alt =>
    alt.getArgs.size == 4 && alt[1]!.getArgs.size == 1 && alt[1]![0]!.getArgs.size == 1
  if !simple then
    return none
  let mut es := #[]
  for h in [0:items.size] do
    let bar := (items[h]!).getArgs[0]!
    if atomVal bar == "|" then
      match bar.getPos?, bar.getTailPos? with
      | some p, some q =>
        es := es.push <| if h == 0 then rep p q "" else rep p q "; "
      | _, _ => pure ()
    else
      return none
  some es

def doWraps (src : String) (stx : Syntax) : R := Id.run do
  let args := stx.getArgs
  let mut r : R := pureR
  for k in [0:args.size] do
    let c := args[k]!
    let ck := kindStr c
    if ck == "Lean.Parser.Term.doSeqIndent" then
      let mut kwTail? : Option String.Pos.Raw := none
      for i in [0:k] do
        if (args[i]!).isAtom then kwTail? := (args[i]!).getTailPos?
      let items := itemChildren c[0].getArgs
      r := r ++ concatR #[emitAll (wrapEdits kwTail? c), sepEdits src doTrailingSep items]
    else if ck == "Lean.Parser.Term.doSeqBracketed" then
      let items := itemChildren c[1].getArgs
      r := r ++ sepEdits src doTrailingSep items
  r

def matchRewrite (src : String) (m : Syntax) : R :=
  if !(emptySlot m[1]! && emptySlot m[2]!) then
    warn (s!"{posStr src (m.getPos?.getD 0)}: unsupported match variant, kept as-is")
  else if m[3]!.getArgs.any fun d => !emptySlot d[0]! then
    warn (s!"{posStr src (m.getPos?.getD 0)}: named discriminant `match h : e` not converted")
  else
    match altEdits m[5]! with
    | none => warn (s!"{posStr src (m.getPos?.getD 0)}: match alternatives contain complex patterns, kept as-is")
    | some aes =>
      concatR #[emit (ins (m[4]!.getTailPos?.getD 0) " {"),
                emitAll aes,
                emit (ins (m[5]!.getTailPos?.getD 0) " }")]

def funRewrite (src : String) (f : Syntax) : R :=
  match altEdits f[1]! with
  | none => warn (s!"{posStr src (f.getPos?.getD 0)}: fun alternatives contain complex patterns, kept as-is")
  | some aes =>
    let atPos := f[0]!.getTailPos?.getD 0
    concatR #[emit (ins atPos " {"),
              emitAll aes,
              emit (ins (f[1]!.getTailPos?.getD 0) " }")]

def fieldOK (f : Syntax) : Bool :=
  kindStr f == "Lean.Parser.Term.structInstField" &&
  f.getArgs.size == 2 && f[0]!.getArgs.size == 2 && f[0]![0]!.isIdent &&
  emptySlot (f[0]![1]!) && f[1]!.getArgs.size == 3 &&
  emptySlot (f[1]![0]!) && emptySlot (f[1]![1]!) &&
  kindStr (f[1]![2]!) == "Lean.Parser.Term.structInstFieldDef"

def whereRewrite (src : String) (w : Syntax) : R :=
  if !(emptySlot w[2]!) then
    warn (s!"{posStr src (w.getPos?.getD 0)}: where ... finally clause not converted")
  else
    let fields := itemChildren w[1]![0]!.getArgs
    if fields.isEmpty then
      match w[0]!.getPos?, w[0]!.getTailPos? with
      | some p, some q => emit (rep p q ":= { }")
      | _, _ => pureR
    else
      let supported := fields.all fun f =>
        let fk := kindStr f
        fk == "Lean.Parser.Term.structInstField" || fk == "Lean.Parser.Term.structInstFieldAbbrev"
      if !supported then
        warn (s!"{posStr src (w.getPos?.getD 0)}: where block contains unsupported item, kept as-is")
      else
        match w[0]!.getPos?, w[0]!.getTailPos?, w[1]!.getTailPos? with
        | some p, some q, some tail =>
          let closeStr := if fields.size == 1 then " ; }" else " }"
          concatR #[emit (rep p q ":= {" (-1)),
                    sepEdits src noTrailingSep fields,
                    emit (ins tail closeStr (-1))]
        | _, _, _ => pureR

def structFieldSupported (f : Syntax) : Bool :=
  let fk := kindStr f
  fk == "Lean.Parser.Command.structSimpleBinder" ||
  fk == "Lean.Parser.Command.structExplicitBinder" ||
  fk == "Lean.Parser.Command.structImplicitBinder" ||
  fk == "Lean.Parser.Command.structInstBinder"

def structCmdRewrite (src : String) (s : Syntax) : R :=
  let p := s.getPos?.getD 0
  if s[4]!.getArgs.size != 3 then
    warn (s!"{posStr src p}: unrecognized structure shape, kept as-is")
  else
    let fc := s[4]!
    if !(emptySlot fc[1]!) then
      warn (s!"{posStr src p}: structure with custom constructor name not converted")
    else
      let fields := fc[2]![0]!.getArgs.filter (fun f => !isNullKind f || !emptySlot f)
      if fields.isEmpty || !(fields.all structFieldSupported) then
        warn (s!"{posStr src p}: structure fields empty or unsupported, kept as-is")
      else
        match fc[0]!.getTailPos?, fc[2]!.getTailPos? with
        | some openAt, some closeAt =>
          concatR #[emit (ins openAt " {" (-1)),
                    sepEdits src noTrailingSep fields,
                    emit (ins closeAt " ; }" (-1))]
        | _, _ => pureR

def byRewrite (src : String) (b : Syntax) : R :=
  let seq := b[1]!
  if seq.getArgs.size != 1 then
    warn (s!"{posStr src (b.getPos?.getD 0)}: unrecognized by block shape, kept as-is")
  else
    let inner := seq[0]!
    let ik := kindStr inner
    let atPos := b[0]!.getTailPos?.getD 0
    if ik == "Lean.Parser.Tactic.tacticSeq1Indented" then
      concatR #[emitAll (wrapEdits (some atPos) inner),
                sepEdits src noTrailingSep (itemChildren inner[0].getArgs)]
    else if ik == "Lean.Parser.Tactic.tacticSeqBracketed" then
      concatR #[sepEdits src noTrailingSep (itemChildren inner[1].getArgs)]
    else
      warn (s!"{posStr src (b.getPos?.getD 0)}: unrecognized tactic sequence shape, kept as-is")

def calcRewrite (src : String) (stx : Syntax) : R :=
  if stx.getArgs.size < 2 then pureR
  else
    let steps := stx[1]!
    if kindStr steps != "Lean.calcSteps" || steps.getArgs.size < 2 then
      warn (s!"{posStr src (stx.getPos?.getD 0)}: unrecognized calc block shape, kept as-is")
    else
      let first := steps[0]!
      let rest := itemChildren steps[1]!.getArgs
      let allSteps := #[first] ++ rest
      let atPos := stx[0]!.getTailPos?.getD 0
      concatR #[emit (ins atPos " {" (-1)),
                sepEdits src noTrailingSep allSteps,
                emit (ins (steps.getTailPos?.getD 0) " }" (-1))]

def tacticBlockParentOK (pk : String) (args : Array Syntax) : Bool :=
  pk == "Lean.cdot" ||
  pk == "Lean.Parser.Term.binderTactic" ||
  pk == "Lean.Parser.Term.byTactic'" ||
  pk == "Lean.Parser.Tactic.case" ||
  pk == "Lean.Parser.Tactic.case'" ||
  pk == "Lean.Parser.Tactic.next" ||
  pk == "Lean.Parser.Tactic.«tacticNext_=>_»" ||
  pk == "Lean.Parser.Tactic.inductionAlt" ||
  pk == "Lean.Parser.Tactic.allGoals" ||
  pk == "Lean.Parser.Tactic.anyGoals" ||
  pk == "Lean.Parser.Tactic.focus" ||
  pk == "Lean.Parser.Tactic.tacticTry_" ||
  pk == "Lean.Parser.Tactic.tacticRepeat_" ||
  pk == "Lean.Parser.Tactic.classical" ||
  (pk == "null" && args.size >= 2 && atomVal args[0]! == "=>")

def tacticSeqWraps (src : String) (stx : Syntax) : R := Id.run do
  let pk := kindStr stx
  if pk == "Lean.Parser.Term.byTactic" then return pureR
  let args := stx.getArgs
  let mut r : R := pureR
  for k in [0:args.size] do
    let c := args[k]!
    let ck := kindStr c
    if ck == "Lean.Parser.Tactic.tacticSeq" && c.getArgs.size == 1 then
      let inner := c[0]!
      let ik := kindStr inner
      if ik == "Lean.Parser.Tactic.tacticSeq1Indented" then
        let items := itemChildren inner[0].getArgs
        if pk == "Lean.Parser.Tactic.paren" then
          r := r ++ sepEdits src noTrailingSep items
        else if tacticBlockParentOK pk args then
          let mut kwTail? : Option String.Pos.Raw := none
          for i in [0:k] do
            if (args[i]!).isAtom then kwTail? := (args[i]!).getTailPos?
          if kwTail?.isNone && k > 0 then
            kwTail? := (args[k - 1]!).getTailPos?
          r := r ++ concatR #[emitAll (wrapEdits kwTail? inner),
                              sepEdits src noTrailingSep items]
        else
          r := r ++ warn (s!"{posStr src (c.getPos?.getD 0)}: unhandled tacticSeq1Indented inside `{pk}`, kept as-is")
      else if ik == "Lean.Parser.Tactic.tacticSeqBracketed" then
        r := r ++ sepEdits src noTrailingSep (itemChildren inner[1].getArgs)
    else if ck == "Lean.Parser.Tactic.Conv.convSeq" && c.getArgs.size == 1 then
      let inner := c[0]!
      let ik := kindStr inner
      if ik == "Lean.Parser.Tactic.Conv.convSeq1Indented" then
        let items := itemChildren inner[0].getArgs
        if pk == "Lean.Parser.Tactic.Conv.paren" then
          r := r ++ sepEdits src noTrailingSep items
        else
          let mut kwTail? : Option String.Pos.Raw := none
          for i in [0:k] do
            if (args[i]!).isAtom then kwTail? := (args[i]!).getTailPos?
          if kwTail?.isNone && k > 0 then
            kwTail? := (args[k - 1]!).getTailPos?
          r := r ++ concatR #[emitAll (wrapEdits kwTail? inner),
                              sepEdits src noTrailingSep items]
      else if ik == "Lean.Parser.Tactic.Conv.convSeqBracketed" then
        r := r ++ sepEdits src noTrailingSep (itemChildren inner[1].getArgs)
  r

def mutualRewrite (src : String) (m : Syntax) : R :=
  if m.getArgs.size != 3 then
    warn (s!"{posStr src (m.getPos?.getD 0)}: unrecognized mutual block shape, kept as-is")
  else
    let atPos := m[0]!.getTailPos?.getD 0
    concatR #[emit (ins atPos " {"),
              sepEdits src noTrailingSep m[1]!.getArgs,
              emit (rep (m[2]!.getPos?.getD 0) (m[2]!.getTailPos?.getD 0) " }")]

def eqnDefRewrite (src : String) (d : Syntax) : R :=
  let p := d.getPos?.getD 0
  if !(emptySlot d[2]!) then
    warn (s!"{posStr src p}: equation definition with where clause kept as-is (layout-sensitive)")
  else if !(d[1]![0]!.getArgs.isEmpty && d[1]![1]!.getArgs.isEmpty) then
    warn (s!"{posStr src p}: equation definition with termination/deriving suffix kept as-is (layout-sensitive)")
  else
    match altEdits d[0]! with
    | none => warn (s!"{posStr src p}: equation definition has complex patterns, kept as-is (layout-sensitive)")
    | some aes =>
      concatR #[emit (ins (d[0]!.getPos?.getD 0) ":= fun { "),
                emitAll aes,
                emit (ins (d[0]!.getTailPos?.getD 0) " }")]

partial def walk (src : String) (stx : Syntax) (inLetChain : Bool := false) : R :=
  match stx with
  | .node _ _ args =>
    let k := kindStr stx
    if k == "Lean.Parser.Term.let" || k == "Lean.Parser.Term.have" then
      let lastIdx := args.size - 1
      let last := args[lastIdx]!
      let wrapR : R :=
        if !inLetChain then
          match stx.getPos?, stx.getTailPos? with
          | some p, some q => emitAll #[ins p "{ " (-1), ins q " }" (-1)]
          | _, _ => pureR
        else pureR
      let hasExplicitSemi := args.size >= 2 && !emptySlot args[lastIdx - 1]!
      let prevTail? : Option String.Pos.Raw :=
        (args.extract 0 lastIdx).foldl (init := none) fun acc a =>
          match a.getTailPos? with | some p => some p | none => acc
      let sepR : R :=
        if hasExplicitSemi then pureR
        else match prevTail?, last.getPos? with
        | some lo, some hi =>
          if !(gapHasSemi src lo hi) then emit (ins lo ";" 1) else pureR
        | _, _ => pureR
      let rec_ := concatR (args.mapIdx fun i a => walk src a (inLetChain := i == lastIdx))
      wrapR ++ sepR ++ doWraps src stx ++ tacticSeqWraps src stx ++ rec_
    else if (k.contains "letI" || k.contains "haveI") && args.size >= 3 then
      let lastIdx := args.size - 1
      let last := args[lastIdx]!
      let hasExplicitSemi := !emptySlot args[lastIdx - 1]!
      let prevTail? : Option String.Pos.Raw :=
        (args.extract 0 lastIdx).foldl (init := none) fun acc a =>
          match a.getTailPos? with | some p => some p | none => acc
      let sepR : R :=
        if hasExplicitSemi then pureR
        else match prevTail?, last.getPos? with
        | some lo, some hi =>
          if !(gapHasSemi src lo hi) then emit (ins lo ";" 1) else pureR
        | _, _ => pureR
      let rec_ := concatR (args.map fun a => walk src a false)
      sepR ++ doWraps src stx ++ tacticSeqWraps src stx ++ rec_
    else
      let specific : R :=
        if k == "Lean.Parser.Term.match" then matchRewrite src stx
        else if k == "Lean.Parser.Term.fun" && args.size ≥ 2 &&
                kindStr args[1]! == "Lean.Parser.Term.matchAlts" then funRewrite src stx
        else if k == "Lean.Parser.Command.whereStructInst" then whereRewrite src stx
        else if k == "Lean.Parser.Command.structure" then structCmdRewrite src stx
        else if k == "Lean.Parser.Term.byTactic" then byRewrite src stx
        else if k == "Lean.calcTactic" || k == "Lean.calc" then calcRewrite src stx
        else if k == "Lean.Parser.Command.mutual" then mutualRewrite src stx
        else if k == "Lean.Parser.Term.matchAltsWhereDecls" then eqnDefRewrite src stx
        else if k.contains "letRec" then
          warn (s!"{posStr src (stx.getPos?.getD 0)}: letRec/where clause kept as-is (layout-sensitive)")
        else if k.contains "computedField" then
          warn (s!"{posStr src (stx.getPos?.getD 0)}: computedField kept as-is (layout-sensitive)")
        else pureR
      let rec_ := concatR (args.map fun a => walk src a false)
      specific ++ doWraps src stx ++ tacticSeqWraps src stx ++ rec_
  | _ => pureR

partial def findEnd (cmds : Array Syntax) (start stop : Nat) : Nat := Id.run do
  let mut d := 1
  let mut i := start
  while i < stop do
    let k := kindStr cmds[i]!
    if k == "Lean.Parser.Command.namespace" || k == "Lean.Parser.Command.section" then
      d := d + 1
    else if k == "Lean.Parser.Command.end" then
      d := d - 1
      if d == 0 then return i
    i := i + 1
  stop

partial def processScope (src : String) (cmds : Array Syntax) (start stop : Nat) : R := Id.run do
  let mut r : R := pureR
  let mut i := start
  let mut prevTail? : Option String.Pos.Raw := none
  while i < stop do
    let c := cmds[i]!
    let k := kindStr c
    if let some pt := prevTail? then
      let headPos := c.getPos?.getD 0
      unless gapHasSemi src pt headPos do
        r := r ++ emit (ins pt ";" 1)
    if k == "Lean.Parser.Command.namespace" || k == "Lean.Parser.Command.section" then
      let j := findEnd cmds (i+1) stop
      if k == "Lean.Parser.Command.namespace" then
        r := r ++ emit (ins (c[1]!.getTailPos?.getD 0) " {" (-1))
      else
        if emptySlot c[2]! then
          r := r ++ emit (ins (c[1]!.getTailPos?.getD 0) " {" (-1))
        else
          r := r ++ emit (ins (c[2]!.getTailPos?.getD 0) " {" (-1))
      r := r ++ processScope src cmds (i+1) j
      if j < stop then
        match cmds[j]!.getPos?, cmds[j]!.getTailPos? with
        | some p, some q => r := r ++ emit (rep p q " }" (-1))
        | _, _ => pure ()
        prevTail? := cmds[j]!.getTailPos?
      else
        let closeAt? :=
          (cmds.extract (i + 1) stop).foldl (init := c.getTailPos?) fun acc x =>
            match x.getTailPos? with | some p => some p | none => acc
        if let some closeAt := closeAt? then
          r := r ++ emit (ins closeAt " }" (-1))
          prevTail? := some closeAt
      i := j + 1
    else
      prevTail? := c.getTailPos?
      i := i + 1
  r

def applyEdits (src : String) (edits : Array Edit) : Except String String := do
  let withIdx := edits.mapIdx fun i e => (e, i)
  let sorted := withIdx.qsort fun a b =>
    if a.1.pos != b.1.pos then a.1.pos < b.1.pos
    else if a.1.prio != b.1.prio then a.1.prio < b.1.prio
    else a.2 < b.2
  let mut out : Array String := #[]
  let mut cursor : String.Pos.Raw := 0
  for (e, _) in sorted do
    if e.pos < cursor then
      throw s!"overlapping edit at byte {e.pos}"
    out := out.push ((src.toRawSubstring.extract cursor e.pos).toString)
    out := out.push e.text
    cursor := max e.stop e.pos
  out := out.push ((src.toRawSubstring.extract cursor src.toRawSubstring.stopPos).toString)
  return String.join out.toList

/-- Inlined dialect preamble (kept in sync with Block.lean so normalized output is self-contained). -/
def dialectDecls : String :=
  "section BlockDialect
open Lean Elab Command

elab \"module \" \"{\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" \";\" : command => do
  for c in (cmds : Array (Syntax)) do
    elabCommand c

elab \"{\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  for c in (cmds : Array (Syntax)) do
    elabCommand c

elab \"namespace \" ns:ident \" {\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  elabCommand (← `(command| namespace $ns))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end $ns))

elab \"section \" ns:ident \" {\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  elabCommand (← `(command| section $ns))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end $ns))

elab \"section \" \"{\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  elabCommand (← `(command| section))
  for c in (cmds : Array (Syntax)) do
    elabCommand c
  elabCommand (← `(command| end))

elab \"mutual \" \"{\" cmds:sepBy(command, \";\", \"; \", allowTrailingSep) \"}\" : command => do
  elabCommand (← `(command| mutual $[$cmds:command]* end))

elab \"noncomputable \" \"section \" \"{\" : command => do
  elabCommand (← `(command| noncomputable section))

elab \"}\" : command => do
  let scope := (← get).scopes.head!
  if scope.header.isEmpty then
    elabCommand (← `(command| end))
  else
    let id := mkIdent scope.header.toName
    elabCommand (← `(command| end $id))

elab \";\" : command => pure ()

syntax (name := blockMutual) (priority := 2000) \"mutual \" \"{\" sepBy(Lean.Parser.Command.declaration, \";\", \"; \", allowTrailingSep) \"}\" : command
macro_rules (kind := blockMutual)
  | `(command| mutual { $[$cmds:declaration];* }) =>
    `(command| mutual $[$cmds:declaration]* end)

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
  \" where \" \"{\" sepBy1(blockStructField, \";\", \"; \", allowTrailingSep) \"}\"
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

syntax:lead (name := blockBy) (priority := 2000) \"by \" \"{\" sepBy(tactic, \";\", \"; \", allowTrailingSep) \"}\" : term
macro_rules (kind := blockBy)
  | `(by { $[$ts:tactic];* }) => `(by $[$ts:tactic];*)

syntax (name := blockTacticFocus) (priority := 2000) \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockTacticFocus)
  | `(tactic| { $[$ts:tactic];* }) => `(tactic| focus ($[$ts:tactic];*))

syntax (name := blockCdot) (priority := 2000) \"· \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockCdot)
  | `(tactic| · { $[$ts:tactic];* }) => `(tactic| focus ($[$ts:tactic];*))

syntax (name := blockCase) (priority := 2000) \"case \" sepBy1(Lean.Parser.Tactic.caseArg, \" | \") \" => \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockCase)
  | `(tactic| case $[$args]|* => { $[$ts:tactic];* }) => `(tactic| case $[$args]|* => ($[$ts:tactic];*))

syntax (name := blockCase') (priority := 2000) \"case' \" sepBy1(Lean.Parser.Tactic.caseArg, \" | \") \" => \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockCase')
  | `(tactic| case' $[$args]|* => { $[$ts:tactic];* }) => `(tactic| case' $[$args]|* => ($[$ts:tactic];*))

syntax (name := blockNext) (priority := 2000) \"next \" Lean.binderIdent* \" => \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockNext)
  | `(tactic| next $[$xs]* => { $[$ts:tactic];* }) => `(tactic| next $[$xs]* => ($[$ts:tactic];*))

syntax (name := blockAllGoals) (priority := 2000) \"all_goals \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockAllGoals)
  | `(tactic| all_goals { $[$ts:tactic];* }) => `(tactic| all_goals ($[$ts:tactic];*))

syntax (name := blockAnyGoals) (priority := 2000) \"any_goals \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockAnyGoals)
  | `(tactic| any_goals { $[$ts:tactic];* }) => `(tactic| any_goals ($[$ts:tactic];*))

syntax (name := blockFocus) (priority := 2000) \"focus \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockFocus)
  | `(tactic| focus { $[$ts:tactic];* }) => `(tactic| focus ($[$ts:tactic];*))

syntax (name := blockTry) (priority := 2000) \"try \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockTry)
  | `(tactic| try { $[$ts:tactic];* }) => `(tactic| try ($[$ts:tactic];*))

syntax (name := blockRepeat) (priority := 2000) \"repeat \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockRepeat)
  | `(tactic| repeat { $[$ts:tactic];* }) => `(tactic| repeat ($[$ts:tactic];*))

syntax (name := blockClassical) (priority := 2000) \"classical \" \"{\" sepBy1(tactic, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockClassical)
  | `(tactic| classical { $[$ts:tactic];* }) => `(tactic| classical ($[$ts:tactic];*))

syntax (name := blockConvBlock) (priority := 2000) \"{\" sepBy1(conv, \";\", \"; \", allowTrailingSep) \"}\" : conv
macro_rules (kind := blockConvBlock)
  | `(conv| { $[$cs:conv];* }) => `(conv| ($[$cs:conv];*))

declare_syntax_cat blockCalcStep
syntax term (\" := \" term)? : blockCalcStep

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
      Macro.throwErrorAt s \"expected `:= <proof>` in calc step\"
  return Syntax.node .none ``Lean.calcSteps #[firstStx, Syntax.node .none `null restArr]

syntax (name := blockCalcTactic) (priority := 2000) \"calc \" \"{\" sepBy1(blockCalcStep, \";\", \"; \", allowTrailingSep) \"}\" : tactic
macro_rules (kind := blockCalcTactic)
  | `(tactic| calc { $[$steps:blockCalcStep];* }) => do
    return Syntax.node .none ``Lean.calcTactic #[mkAtom \"calc\", ← buildBlockCalcSteps steps]

syntax:lead (name := blockCalcTerm) (priority := 2000) \"calc \" \"{\" sepBy1(blockCalcStep, \";\", \"; \", allowTrailingSep) \"}\" : term
macro_rules (kind := blockCalcTerm)
  | `(term| calc { $[$steps:blockCalcStep];* }) => do
    return Syntax.node .none ``Lean.calc #[mkAtom \"calc\", ← buildBlockCalcSteps steps]

declare_syntax_cat blockStructInstItem
syntax (priority := 1000) Lean.Parser.Term.structInstField : blockStructInstItem
syntax (priority := 500) ident : blockStructInstItem

syntax (name := semiStructLit) (priority := 2000)
  \"{\" (atomic(term \" with \"))? blockStructInstItem \"; \" sepBy(blockStructInstItem, \";\", \"; \", allowTrailingSep) \"}\" : term

macro_rules (kind := semiStructLit)
  | `({ $[$src with]? $f:blockStructInstItem ; $[$fs:blockStructInstItem];* }) => do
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
      if i > 0 then sepArr := sepArr.push (mkAtom \",\")
      sepArr := sepArr.push allRaw[i]!
    let fieldsNode := Syntax.node .none ``Lean.Parser.Term.structInstFields #[Syntax.node .none `null sepArr]
    let srcNode := match src with
      | some s => Syntax.node .none `null #[Syntax.node .none `null #[s.raw], mkAtom \"with\"]
      | none => Syntax.node .none `null #[]
    return Syntax.node .none ``Lean.Parser.Term.structInst #[
      mkAtom \"{\", srcNode, fieldsNode,
      Syntax.node .none `null #[],
      Syntax.node .none `null #[],
      mkAtom \"}\"
    ]

syntax:lead \"match \" term \" with \" \"{\" sepBy(term \" => \" term, \";\", \"; \", allowTrailingSep) \"}\" : term
macro_rules
  | `(match $e with { $[$ps => $es];* }) => `(match ($e) with $[| $ps => $es]*)

syntax:lead \"fun \" \"{\" sepBy(term \" => \" term, \";\", \"; \", allowTrailingSep) \"}\" : term
macro_rules
  | `(fun { $[$ps => $es];* }) => `(fun $[| $ps => $es]*)

syntax (name := blockLetBlock) (priority := 2000) \"{\" \"let \" letDecl \"; \" term \";\"? \"}\" : term
macro_rules (kind := blockLetBlock)
  | `({ let $d:letDecl ; $body:term $[;]? }) => `(let $d:letDecl ; $body)

syntax (name := blockHaveBlock) (priority := 2000) \"{\" \"have \" letDecl \"; \" term \";\"? \"}\" : term
macro_rules (kind := blockHaveBlock)
  | `({ have $d:letDecl ; $body:term $[;]? }) => `(have $d:letDecl ; $body)

end BlockDialect"

/-- True if a top-level command can affect subsequent parsing (scopes, opens, or syntax/notation). -/
def isParserAffectingCmd (c : Syntax) : Bool :=
  let k := kindStr c
  k == "Lean.Parser.Command.open" ||
  k == "Lean.Parser.Command.namespace" ||
  k == "Lean.Parser.Command.section" ||
  k == "Lean.Parser.Command.end" ||
  k == "Lean.Parser.Command.set_option" ||
  k == "Lean.Parser.Command.syntax" ||
  k == "Lean.Parser.Command.syntaxAbbrev" ||
  k == "Lean.Parser.Command.syntaxCat" ||
  k == "Lean.Parser.Command.notation" ||
  k == "Lean.Parser.Command.mixfix" ||
  k == "Lean.Parser.Command.macro" ||
  k == "Lean.Parser.Command.macro_rules" ||
  k == "Lean.Parser.Command.elab" ||
  k == "Lean.Parser.Command.elab_rules" ||
  k == "Lean.Parser.Command.scoped" ||
  k == "Lean.Parser.Command.local"

/-- Parse all commands in a file while maintaining active namespaces, `open` / `open scoped`
    declarations, and local syntax/notations (without elaborating theorem/def bodies). -/
unsafe def parseModuleWithScopes (env : Environment) (fileName src : String) : IO (Array Syntax) := do
  let ictx := Parser.mkInputContext src fileName
  let (_header, pstate, messages) ← Parser.parseHeader ictx
  let mut pstate := pstate
  let mut messages := messages
  let mut cmdState := Elab.Command.mkState env {} {}
  let cmdCtx : Elab.Command.Context := {
    fileName := fileName
    fileMap := ictx.fileMap
    snap? := none
    cancelTk? := none
  }
  let mut cmds : Array Syntax := #[]
  repeat
    let scope := cmdState.scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env := cmdState.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let (cmd, pstate', messages') := Parser.parseCommand ictx pmctx pstate messages
    pstate := pstate'
    messages := messages'
    if Parser.isTerminalCommand cmd then
      break
    cmds := cmds.push cmd
    if isParserAffectingCmd cmd then
      try
        let (_, cmdState') ← ((Elab.Command.elabCommand cmd).run cmdCtx |>.run cmdState).toIO (fun _ => IO.userError "elab")
        cmdState := cmdState'
      catch _ =>
        pure ()
  if messages.hasErrors then
    for m in messages.toList do
      if m.severity == .error then
        IO.eprintln (← m.toString)
    throw (IO.userError s!"failed to parse {fileName}")
  return cmds

unsafe def runWithEnv (env : Environment) (inp outp : String) (importMod? : Option String := none) : IO Unit := do
  let src := (← IO.FS.readFile ⟨inp⟩).crlfToLf
  let (imports, _, _) ← Lean.Elab.parseImports src inp
  let cmds ← parseModuleWithScopes env inp src
  if cmds.isEmpty then
    throw (IO.userError "no commands found in input file")
  let stx := Syntax.node .none `null cmds
  let (e1, w1) := walk src stx
  let (e2, w2) := processScope src cmds 0 cmds.size
  let firstPos := cmds[0]!.getPos?.getD 0
  let lastPos := cmds[cmds.size - 1]!.getTailPos?.getD 0
  let openExtras : Array Edit :=
    match importMod? with
    | some modName =>
      let modId := modName.toName
      let impEdit :=
        if imports.any (·.module == modId) then #[]
        else #[ins 0 s!"import {modName}\n"]
      impEdit ++ #[ins firstPos "module { "]
    | none =>
      let importHeader :=
        if imports.any (·.module == `Lean) then #[]
        else #[ins 0 "import Lean\n\n"]
      importHeader ++ #[
        ins firstPos ("-- ==== Block dialect preamble (generated by blocknorm) ====\n" ++ dialectDecls ++ "\n\n-- ==== Normalized code ====\nmodule { ")
      ]
  let closeExtras := #[ins lastPos " };" 2]
  for w in w1 ++ w2 do
    IO.println s!"[warning] {w}"
  match applyEdits src (openExtras ++ e1 ++ e2 ++ closeExtras) with
  | .error e => throw (IO.userError e)
  | .ok out =>
    IO.FS.writeFile ⟨outp⟩ out
    IO.println s!"Wrote: {outp}"

unsafe def loadEnvFor (imports : Array Import) : IO Environment := do
  let base : Array Import := #[{module := `Init}, {module := `Lean}]
  let imps := base ++ imports.filter fun i => !base.any (·.module == i.module)
  Lean.importModules (loadExts := true) imps {} 0

unsafe def run (inp outp : String) (importMod? : Option String := none) : IO Unit := do
  let src := (← IO.FS.readFile ⟨inp⟩).crlfToLf
  let (imports, _, _) ← Lean.Elab.parseImports src inp
  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← loadEnvFor imports
  runWithEnv env inp outp importMod?

unsafe def runBatch (pairs : List (String × String)) (importMod? : Option String) : IO Unit := do
  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot)
  let mut cache : Array (Array Name × Environment) := #[]
  for (inp, outp) in pairs do
    let src := (← IO.FS.readFile ⟨inp⟩).crlfToLf
    let (imports, _, _) ← Lean.Elab.parseImports src inp
    let key := imports.map (·.module)
    let env ← match cache.find? (·.1 == key) with
      | some (_, e) => pure e
      | none =>
        let e ← loadEnvFor imports
        cache := cache.push (key, e)
        pure e
    try
      runWithEnv env inp outp importMod?
    catch e =>
      IO.eprintln s!"[error] {inp}: {e}"

def parsePairs : List String → Option (List (String × String))
  | [] => some []
  | a :: b :: rest => (parsePairs rest).map ((a, b) :: ·)
  | [_] => none

unsafe def main (args : List String) : IO Unit := do
  match args with
  | "--batch" :: "--import" :: modName :: rest =>
    match parsePairs rest with
    | some pairs => runBatch pairs (some modName)
    | none => IO.println "Usage: lean --run blocknorm.lean --batch [--import <Module>] <in1> <out1> ..."
  | "--batch" :: rest =>
    match parsePairs rest with
    | some pairs => runBatch pairs none
    | none => IO.println "Usage: lean --run blocknorm.lean --batch [--import <Module>] <in1> <out1> ..."
  | ["--import", modName, inp] =>
    run inp (inp ++ ".block.lean") (some modName)
  | ["--import", modName, inp, outp] =>
    run inp outp (some modName)
  | [inp] =>
    run inp (inp ++ ".block.lean") none
  | [inp, outp] =>
    run inp outp none
  | _ =>
    IO.println "Usage: lean --run blocknorm.lean [--batch] [--import <Module>] <input.lean> [output.lean]"
