import Lean

/-!
# blockfmt — BlockLean Code Formatter

Reformats block-dialect Lean 4 files with 4-space K&R / 1TBS indentation,
LF line endings, inline short struct literals and single-tactic `by { rfl }`,
while preserving header imports, preambles, comments, and blank lines.

Usage:
    lean --run blockfmt.lean <input.lean> [output.lean]
-/

namespace BlockFmt

structure Config where
  indentSize       : Nat := 4
  maxInlineStruct  : Nat := 68
  maxInlineBy      : Nat := 40
  deriving Inhabited

inductive TokKind where
  | openBlock
  | closeBlock
  | semi
  | lineComment
  | blockComment
  | other
  deriving BEq, Inhabited

structure Tok where
  kind           : TokKind
  text           : String
  spaceBefore    : Bool
  newlinesBefore : Nat
  lo             : Nat := 0
  hi             : Nat := 0
  deriving Inhabited

private def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def isDelim (c : Char) : Bool :=
  c == '{' || c == '}' || c == ';'

private def scanString (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut j := i + 1
  while j < cs.size do
    let c := cs[j]!
    if c == '\\' then
      j := j + 2
    else if c == '"' then
      return j + 1
    else
      j := j + 1
  j

private def scanCharLit (cs : Array Char) (i : Nat) : Option Nat :=
  if i + 1 >= cs.size then none
  else if cs[i + 1]! == '\\' then
    if i + 3 < cs.size && cs[i + 3]! == '\'' then some (i + 4)
    else none
  else if i + 2 < cs.size && cs[i + 2]! == '\'' then
    some (i + 3)
  else
    none

private def scanGuillemet (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut j := i + 1
  while j < cs.size do
    if cs[j]! == '»' then return j + 1
    j := j + 1
  j

private def scanBlockComment (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut j := i + 2
  let mut depth := 1
  while j < cs.size && depth > 0 do
    if j + 1 < cs.size && cs[j]! == '/' && cs[j + 1]! == '-' then
      depth := depth + 1
      j := j + 2
    else if j + 1 < cs.size && cs[j]! == '-' && cs[j + 1]! == '/' then
      depth := depth - 1
      j := j + 2
    else
      j := j + 1
  j

private def sliceChars (cs : Array Char) (lo hi : Nat) : String := Id.run do
  let mut s := ""
  for k in [lo:hi] do
    s := s.push cs[k]!
  s

def tokenize (src : String) : Array Tok := Id.run do
  let cs := src.toList.toArray
  let mut toks : Array Tok := #[]
  let mut i := 0
  let mut spaceBefore := false
  let mut newlinesBefore := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '\n' then
      newlinesBefore := newlinesBefore + 1
      spaceBefore := true
      i := i + 1
    else if c == ' ' || c == '\t' || c == '\r' then
      spaceBefore := true
      i := i + 1
    else if c == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
      let start := i
      i := i + 2
      while i < cs.size && cs[i]! != '\n' do
        i := i + 1
      toks := toks.push ⟨.lineComment, sliceChars cs start i, spaceBefore, newlinesBefore, start, i⟩
      spaceBefore := false
      newlinesBefore := 0
    else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '-' then
      let start := i
      i := scanBlockComment cs i
      toks := toks.push ⟨.blockComment, sliceChars cs start i, spaceBefore, newlinesBefore, start, i⟩
      spaceBefore := false
      newlinesBefore := 0
    else if c == '{' then
      toks := toks.push ⟨.openBlock, "{", spaceBefore, newlinesBefore, i, i + 1⟩
      spaceBefore := false
      newlinesBefore := 0
      i := i + 1
    else if c == '}' then
      toks := toks.push ⟨.closeBlock, "}", spaceBefore, newlinesBefore, i, i + 1⟩
      spaceBefore := false
      newlinesBefore := 0
      i := i + 1
    else if c == '<' && i + 2 < cs.size && cs[i + 1]! == ';' && cs[i + 2]! == '>' then
      toks := toks.push ⟨.other, "<;>", spaceBefore, newlinesBefore, i, i + 3⟩
      spaceBefore := false
      newlinesBefore := 0
      i := i + 3
    else if c == ';' then
      toks := toks.push ⟨.semi, ";", spaceBefore, newlinesBefore, i, i + 1⟩
      spaceBefore := false
      newlinesBefore := 0
      i := i + 1
    else
      let start := i
      while i < cs.size do
        let ch := cs[i]!
        if isWsChar ch || isDelim ch then
          break
        if ch == '<' && i + 2 < cs.size && cs[i + 1]! == ';' && cs[i + 2]! == '>' then
          break
        if ch == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
          break
        if ch == '/' && i + 1 < cs.size && cs[i + 1]! == '-' then
          break
        if ch == '"' then
          i := scanString cs i
        else if ch == '«' then
          i := scanGuillemet cs i
        else if ch == '\'' then
          match scanCharLit cs i with
          | some next => i := next
          | none => i := i + 1
        else
          i := i + 1
      toks := toks.push ⟨.other, sliceChars cs start i, spaceBefore, newlinesBefore, start, i⟩
      spaceBefore := false
      newlinesBefore := 0
  toks

private def updateBrackets (s : String) (paren brack : Int) : Int × Int := Id.run do
  let cs := s.toList.toArray
  let mut p := paren
  let mut b := brack
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '"' then
      i := scanString cs i
    else if c == '«' then
      i := scanGuillemet cs i
    else if c == '\'' then
      match scanCharLit cs i with
      | some next => i := next
      | none => i := i + 1
    else
      if c == '(' then p := p + 1
      else if c == ')' && p > 0 then p := p - 1
      else if c == '[' then b := b + 1
      else if c == ']' && b > 0 then b := b - 1
      i := i + 1
  (p, b)

private def startsWithAt (cs : Array Char) (i : Nat) (s : String) : Bool := Id.run do
  let target := s.toList.toArray
  if i + target.size > cs.size then return false
  for k in [0:target.size] do
    if cs[i + k]! != target[k]! then return false
  true

/-- Find the first balanced top-level `module { ... };` or `{ ... };` span as `(start, openPos, end)`. -/
private def findTopLevelBlockSpan (src : String) : Option (Nat × Nat × Nat) := Id.run do
  let cs := src.toList.toArray
  let mut i := 0
  let mut paren : Int := 0
  let mut brack : Int := 0
  let mut atLineStart := true
  while i < cs.size do
    let c := cs[i]!
    if c == '\n' then
      atLineStart := true
      i := i + 1
    else if c == ' ' || c == '\t' || c == '\r' then
      i := i + 1
    else if c == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
      i := i + 2
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '-' then
      i := scanBlockComment cs i
      atLineStart := false
    else if c == '"' then
      i := scanString cs i
      atLineStart := false
    else if c == '«' then
      i := scanGuillemet cs i
      atLineStart := false
    else if c == '\'' then
      match scanCharLit cs i with
      | some next => i := next
      | none => i := i + 1
      atLineStart := false
    else if c == '(' then
      paren := paren + 1
      atLineStart := false
      i := i + 1
    else if c == ')' then
      if paren > 0 then paren := paren - 1
      atLineStart := false
      i := i + 1
    else if c == '[' then
      brack := brack + 1
      atLineStart := false
      i := i + 1
    else if c == ']' then
      if brack > 0 then brack := brack - 1
      atLineStart := false
      i := i + 1
    else if paren == 0 && brack == 0 && atLineStart &&
            (c == '{' || (startsWithAt cs i "module" && i + 6 < cs.size && isWsChar cs[i + 6]!)) then
      let start := i
      let mut openPos := i
      if c != '{' then
        let mut j := i + 6
        while j < cs.size && (cs[j]! == ' ' || cs[j]! == '\t' || cs[j]! == '\r' || cs[j]! == '\n') do
          j := j + 1
        if j < cs.size && cs[j]! == '{' then
          openPos := j
        else
          atLineStart := false
          i := i + 1
          continue
      let mut depth : Nat := 1
      i := openPos + 1
      while i < cs.size && depth > 0 do
        let ch := cs[i]!
        if ch == '-' && i + 1 < cs.size && cs[i + 1]! == '-' then
          i := i + 2
          while i < cs.size && cs[i]! != '\n' do i := i + 1
        else if ch == '/' && i + 1 < cs.size && cs[i + 1]! == '-' then
          i := scanBlockComment cs i
        else if ch == '"' then
          i := scanString cs i
        else if ch == '«' then
          i := scanGuillemet cs i
        else if ch == '\'' then
          match scanCharLit cs i with
          | some next => i := next
          | none => i := i + 1
        else if ch == '{' then
          depth := depth + 1
          i := i + 1
        else if ch == '}' then
          depth := depth - 1
          i := i + 1
        else
          i := i + 1
      if depth == 0 then
        -- Consume optional trailing `;` immediately after the outer `}`.
        let mut endIdx := i
        let mut k := i
        while k < cs.size && (cs[k]! == ' ' || cs[k]! == '\t') do
          k := k + 1
        if k < cs.size && cs[k]! == ';' then
          endIdx := k + 1
        return some (start, openPos, endIdx)
      else
        return none
    else
      atLineStart := false
      i := i + 1
  none

mutual
inductive Elem where
  | tok   (t : Tok)
  | block (items : Array Item) (trailingComments : Array Tok) (hadSemi : Bool) (spaceBefore : Bool) (rawLo : Nat) (rawHi : Nat)
  deriving Inhabited

structure Item where
  elems       : Array Elem
  blankBefore : Bool := false
  deriving Inhabited
end

/-- Parse from `pos` (right after `{`) up to the matching `}`. -/
partial def parseBlock (toks : Array Tok) (pos : Nat) : Array Item × Array Tok × Bool × Nat × Nat := Id.run do
  let mut items : Array Item := #[]
  let mut cur : Array Elem := #[]
  let mut curBlank := false
  let mut pendingBlank := false
  let mut hadSemi := false
  let mut paren : Int := 0
  let mut brack : Int := 0
  let mut i := pos
  while i < toks.size do
    let t := toks[i]!
    match t.kind with
    | .closeBlock =>
      if !cur.isEmpty then
        let onlyComments := cur.all fun
          | .tok tk => tk.kind == .lineComment || tk.kind == .blockComment
          | _ => false
        if onlyComments then
          let cs := cur.filterMap fun
            | .tok tk => some tk
            | _ => none
          return (items, cs, hadSemi, i + 1, t.lo)
        else
          items := items.push ⟨cur, curBlank⟩
      return (items, #[], hadSemi, i + 1, t.lo)
    | .semi =>
      if paren > 0 || brack > 0 then
        cur := cur.push (.tok t)
      else
        hadSemi := true
        if !cur.isEmpty then
          items := items.push ⟨cur, curBlank⟩
          cur := #[]
          curBlank := false
        if t.newlinesBefore ≥ 2 then
          pendingBlank := true
      i := i + 1
    | .openBlock =>
      if cur.isEmpty then
        curBlank := pendingBlank || t.newlinesBefore ≥ 2
        pendingBlank := false
      let (subItems, subTrail, subSemi, nextI, closeLo) := parseBlock toks (i + 1)
      cur := cur.push (.block subItems subTrail subSemi t.spaceBefore t.hi closeLo)
      i := nextI
    | _ =>
      if cur.isEmpty then
        curBlank := pendingBlank || t.newlinesBefore ≥ 2
        pendingBlank := false
      if t.kind == .other then
        let (p', b') := updateBrackets t.text paren brack
        paren := p'
        brack := b'
      cur := cur.push (.tok t)
      i := i + 1
  if !cur.isEmpty then
    items := items.push ⟨cur, curBlank⟩
  let endPos := if toks.isEmpty then 0 else toks[toks.size - 1]!.hi
  (items, #[], hadSemi, i, endPos)

private def mkIndent (cfg : Config) (level : Nat) : String :=
  String.ofList (List.replicate (level * cfg.indentSize) ' ')

private def isCommentElem : Elem → Bool
  | .tok t => t.kind == .lineComment || t.kind == .blockComment
  | _ => false

private def hasNestedBlock (elems : Array Elem) : Bool :=
  elems.any fun
    | .block .. => true
    | _ => false

private def hasComment (elems : Array Elem) : Bool :=
  elems.any isCommentElem

private def isBlockKeyword (w : String) : Bool :=
  w == "namespace" || w == "section" || w == "mutual" || w == "where" ||
  w == "do" || w == "then" || w == "else" || w == "with" ||
  w == "fun" || w == "by" || w == ":="

private def firstNonCommentTok (elems : Array Elem) : Option Tok :=
  elems.findSome? fun
    | .tok t => if t.kind == .other then some t else none
    | _ => none

private def isStructAssignItem (elems : Array Elem) : Bool :=
  match firstNonCommentTok elems with
  | some t =>
    t.text != "let" && t.text != "have" &&
    elems.any fun
      | .tok tk => tk.kind == .other && tk.text == ":="
      | _ => false
  | none => false

private def lastElemIsBlock (elems : Array Elem) : Bool :=
  if elems.isEmpty then false
  else
    match elems[elems.size - 1]! with
    | .block .. => true
    | _ => false

private def itemHasBlankBefore (elems : Array Elem) : Bool :=
  if elems.isEmpty then false
  else
    match elems[0]! with
    | .tok t => t.newlinesBefore ≥ 2
    | .block .. => false

private def itemStartsWithLetOrHave (elems : Array Elem) : Bool :=
  match firstNonCommentTok elems with
  | some t => t.text == "let" || t.text == "have"
  | none => false

/-- Return the index right after `:=` when an item has the form `def/theorem/... := let/have ...`. -/
private def findDefLetBreak (elems : Array Elem) : Option Nat := Id.run do
  let some first := firstNonCommentTok elems | return none
  let isDecl := first.text == "def" || first.text == "theorem" || first.text == "lemma" ||
                first.text == "instance" || first.text == "example" || first.text == "private" ||
                first.text == "protected" || first.text == "partial" || first.text == "unsafe"
  if !isDecl then return none
  let mut seenAssign := false
  for k in [0:elems.size] do
    match elems[k]! with
    | .tok t =>
      if !seenAssign && t.text == ":=" then
        seenAssign := true
      else if seenAssign && t.kind == .other then
        if t.text == "let" || t.text == "have" then
          return some k
        else
          return none
    | .block .. =>
      if seenAssign then return none
  none

private def renderInlineElems (elems : Array Elem) : String := Id.run do
  let mut out := ""
  let mut first := true
  for e in elems do
    match e with
    | .tok t =>
      if !first then
        if t.spaceBefore || t.newlinesBefore > 0 then
          out := out ++ " "
      out := out ++ t.text
      first := false
    | .block .. =>
      first := false
  out

private def renderInlineBlock (items : Array Item) (hadSemi : Bool) (addTrailingSemi : Bool) : String := Id.run do
  if items.isEmpty then return "{}"
  let mut parts : Array String := #[]
  for it in items do
    parts := parts.push (renderInlineElems it.elems)
  let sep := if hadSemi then "; " else " "
  let body := String.intercalate sep parts.toList
  let trail := if hadSemi && addTrailingSemi then ";" else ""
  "{ " ++ body ++ trail ++ " }"

private def isByWord (w : String) : Bool :=
  w == "by" || w.endsWith "(by" || w.endsWith "⟨by" || w.endsWith "[by"

/-- Return `some singleLine` if a block should stay inline, or `none` to expand across lines. -/
private def tryInlineBlock (cfg : Config) (prevWord : String) (prevPrevWord : String)
    (items : Array Item) (trailingComments : Array Tok) (hadSemi : Bool) : Option String :=
  if !trailingComments.isEmpty then none
  else if items.any (fun it => hasNestedBlock it.elems || hasComment it.elems) then none
  else if items.isEmpty then some "{}"
  else
    -- Implicit binders `{α : Type}`, subtypes `{ n : Nat // n > 0 }`, and comma struct literals `{ x := 1, y := 2 }`.
    if !hadSemi && !isBlockKeyword prevWord && !isByWord prevWord && prevWord != "structure" then
      let body := renderInlineElems items[0]!.elems
      if body.length ≤ cfg.maxInlineStruct then
        some ("{ " ++ body ++ " }")
      else none
    -- Short tactic block `by { rfl }` or `by { simp; bound }`.
    else if isByWord prevWord then
      let s := renderInlineBlock items (items.size > 1) false
      if s.length ≤ cfg.maxInlineBy then some s else none
    -- Short struct initializer `:= { x := 0; y := 0; }`.
    else if prevWord == ":=" && prevPrevWord != "fun" && items.all (fun it => isStructAssignItem it.elems) then
      let s := renderInlineBlock items hadSemi hadSemi
      if s.length ≤ cfg.maxInlineStruct then some s else none
    else
      none

private def hasLayoutTactic (items : Array Item) : Bool :=
  items.any fun it =>
    let hasBar := it.elems.any fun
      | .tok t => t.kind == .other && t.text == "|"
      | _ => false
    let hasArrow := it.elems.any fun
      | .tok t => t.kind == .other && t.text == "=>"
      | _ => false
    let hasBullet := it.elems.any fun
      | .tok t => t.kind == .other && t.text == "·"
      | _ => false
    let startsBarOrCase := match firstNonCommentTok it.elems with
      | some t => t.text == "|" || t.text == "case"
      | none => false
    (hasBar && hasArrow) || hasBullet || startsBarOrCase

private def leadingSpaces (s : String) : Nat := Id.run do
  let mut n : Nat := 0
  for c in s.toList do
    if c == ' ' then n := n + 1
    else if c == '\t' then n := n + 4
    else break
  return n

private def trimRightSpaces (s : String) : String :=
  s.trimAsciiEnd.toString

private def isLayoutEqnDef (elems : Array Elem) : Bool :=
  let hasBar := elems.any fun
    | .tok t => t.kind == .other && t.text == "|"
    | _ => false
  let hasArrow := elems.any fun
    | .tok t => t.kind == .other && t.text == "=>"
    | _ => false
  hasBar && hasArrow

private def isLayoutStructure (elems : Array Elem) : Bool := Id.run do
  let some first := firstNonCommentTok elems | return false
  if first.text != "structure" && first.text != "class" then return false
  for k in [0:elems.size] do
    match elems[k]! with
    | .tok t =>
      if t.kind == .other && t.text == "where" then
        -- Only a block structure if the next non-comment element right after `where` is `.block`.
        for j in [k + 1 : elems.size] do
          match elems[j]! with
          | .tok nt =>
            if nt.kind != .lineComment && nt.kind != .blockComment then
              return true
          | .block .. => return false
        return true
    | _ => pure ()
  false

private def elemSpanLo (e : Elem) : Option Nat :=
  match e with
  | .tok t => some t.lo
  | .block _ _ _ _ rawLo _ => if rawLo > 0 then some (rawLo - 1) else some 0

private def elemSpanHi (e : Elem) : Option Nat :=
  match e with
  | .tok t => some t.hi
  | .block _ _ _ _ _ rawHi => some (rawHi + 1)

/-- Preserve relative indentation inside layout-sensitive items such as parameterized `structure ... where`. -/
private def reindentRawItem (cfg : Config) (level : Nat) (rawItem : String) (addSemi : Bool) : String := Id.run do
  let rawLines := rawItem.splitOn "\n"
  let arr := rawLines.toArray
  let mut lo := 0
  let mut hi := arr.size
  while lo < hi && (arr[lo]!).trimAscii.toString.isEmpty do
    lo := lo + 1
  while hi > lo && (arr[hi - 1]!).trimAscii.toString.isEmpty do
    hi := hi - 1
  if lo >= hi then
    return ""
  let target0 := mkIndent cfg level
  let targetSub := mkIndent cfg (level + 1)
  let mut minSub : Option Nat := none
  for k in [lo + 1 : hi] do
    let line := arr[k]!
    if !line.trimAscii.toString.isEmpty then
      let ind := leadingSpaces line
      minSub := match minSub with
        | none => some ind
        | some m => some (Nat.min m ind)
  let baseSub := minSub.getD 0
  let mut out := target0 ++ (trimRightSpaces arr[lo]!).trimAsciiStart.toString
  for k in [lo + 1 : hi] do
    let line := trimRightSpaces arr[k]!
    if line.isEmpty then
      out := out ++ "\n" ++ targetSub
    else
      let dropped := String.ofList (line.toList.drop baseSub)
      out := out ++ "\n" ++ targetSub ++ dropped
  if addSemi then
    out := out ++ ";"
  out

/-- Preserve relative indentation inside layout-sensitive `by { ... }` blocks, aligning base indent to `level + 1`. -/
private def reindentRawBlock (cfg : Config) (level : Nat) (rawBody : String) : String := Id.run do
  let rawLines := rawBody.splitOn "\n"
  let mut lo := 0
  let mut hi := rawLines.length
  let arr := rawLines.toArray
  while lo < hi && (arr[lo]!).trimAscii.toString.isEmpty do
    lo := lo + 1
  while hi > lo && (arr[hi - 1]!).trimAscii.toString.isEmpty do
    hi := hi - 1
  if lo >= hi then
    return "{}"
  let mut minInd : Option Nat := none
  for k in [lo:hi] do
    let line := arr[k]!
    if !line.trimAscii.toString.isEmpty then
      let ind := leadingSpaces line
      minInd := match minInd with
        | none => some ind
        | some m => some (Nat.min m ind)
  let base := minInd.getD 0
  let target := mkIndent cfg (level + 1)
  let mut out := "{\n"
  for k in [lo:hi] do
    let line := trimRightSpaces arr[k]!
    if line.isEmpty then
      out := out ++ target ++ "\n"
    else
      let dropped := String.ofList (line.toList.drop base)
      out := out ++ target ++ dropped ++ "\n"
  out ++ mkIndent cfg level ++ "}"

mutual

partial def formatItem (cfg : Config) (blockChars : Array Char) (level : Nat) (elems : Array Elem) (needSemi : Bool)
    (isStructBody : Bool) (allowTrailingSemi : Bool := true) : String := Id.run do
  let mut idx := 0
  let mut out := ""
  while idx < elems.size do
    match elems[idx]! with
    | .tok t =>
      if t.kind == .lineComment || t.kind == .blockComment then
        out := out ++ mkIndent cfg level ++ t.text ++ "\n"
        idx := idx + 1
      else
        break
    | _ => break

  if idx >= elems.size then
    return out

  -- Split off trailing comments so the item semicolon stays before them.
  let mut stopIdx := elems.size
  let mut tailComments : Array Tok := #[]
  while stopIdx > idx do
    match elems[stopIdx - 1]! with
    | .tok t =>
      if t.kind == .lineComment || t.kind == .blockComment then
        tailComments := #[t] ++ tailComments
        stopIdx := stopIdx - 1
      else
        break
    | _ => break

  let rest := elems.extract idx stopIdx
  if isLayoutStructure rest || isLayoutEqnDef rest then
    match elemSpanLo rest[0]!, elemSpanHi rest[rest.size - 1]! with
    | some rLo, some rHi =>
      let mut res := out ++ reindentRawItem cfg level (sliceChars blockChars rLo rHi) (isStructBody || needSemi || allowTrailingSemi)
      for tc in tailComments do
        if tc.newlinesBefore > 0 then
          res := res ++ "\n" ++ mkIndent cfg level ++ tc.text
        else
          res := res ++ " " ++ tc.text
      return res
    | _, _ => pure ()

  let breakAt? := findDefLetBreak rest

  out := out ++ mkIndent cfg level
  let mut first := true
  let mut prevWord := ""
  let mut prevPrevWord := ""
  let mut curLevel := level
  let mut endedWithMultilineBlock := false

  for k in [0:rest.size] do
    if breakAt? == some k then
      curLevel := level + 1
      out := out ++ "\n" ++ mkIndent cfg curLevel
      first := true

    match rest[k]! with
    | .tok t =>
      endedWithMultilineBlock := false
      if t.kind == .lineComment then
        let contLevel := if curLevel == level then level + 1 else curLevel
        out := out ++ " " ++ t.text ++ "\n" ++ mkIndent cfg contLevel
        first := true
      else if t.kind == .blockComment then
        if !first then out := out ++ " "
        out := out ++ t.text
        first := false
      else
        if !first && t.kind != .semi then
          if t.spaceBefore || t.newlinesBefore > 0 then
            out := out ++ " "
        out := out ++ t.text
        if t.text == "with" && !allowTrailingSemi && k + 1 < rest.size then
          out := out ++ "\n" ++ mkIndent cfg (curLevel + 1)
          first := true
        else
          first := false
        prevPrevWord := prevWord
        prevWord := t.text
    | .block subItems subTrail subSemi spaceBefore rawLo rawHi =>
      let isStructSub := prevWord == "where" && prevPrevWord != ""
      let nextIsBlockCont :=
        if k + 1 < rest.size then
          match rest[k + 1]! with
          | .tok nt => nt.text == "else" || nt.text == "catch" || nt.text == "finally" ||
                       nt.text == "deriving" || nt.text == "|"
          | _ => false
        else false
      let hasFollowingExpr := k + 1 < rest.size && !nextIsBlockCont
      let blockLevel := if hasFollowingExpr then curLevel + 1 else curLevel
      if isByWord prevWord && hasLayoutTactic subItems then
        if !first then
          out := out ++ " "
        out := out ++ reindentRawBlock cfg blockLevel (sliceChars blockChars rawLo rawHi)
        first := false
        endedWithMultilineBlock := true
      else
        match tryInlineBlock cfg prevWord prevPrevWord subItems subTrail subSemi with
        | some inlineStr =>
          if !first && (spaceBefore || isBlockKeyword prevWord || isByWord prevWord) then
            out := out ++ " "
          out := out ++ inlineStr
          first := false
          endedWithMultilineBlock := false
        | none =>
          if !first then
            out := out ++ " "
          out := out ++ formatBlock cfg blockChars blockLevel subItems subTrail isStructSub subSemi
          first := false
          endedWithMultilineBlock := true
      prevPrevWord := prevWord
      prevWord := "}"

  if isStructBody || needSemi || (allowTrailingSemi && !endedWithMultilineBlock) then
    out := out ++ ";"

  for tc in tailComments do
    if tc.newlinesBefore > 0 then
      out := out ++ "\n" ++ mkIndent cfg level ++ tc.text
    else
      out := out ++ " " ++ tc.text

  out

partial def formatBlock (cfg : Config) (blockChars : Array Char) (level : Nat)
    (items : Array Item) (trailingComments : Array Tok) (isStructBody : Bool) (hadSemi : Bool := true) : String := Id.run do
  if items.isEmpty && trailingComments.isEmpty then
    return "{}"
  let isSetBuilder := !items.isEmpty && (items[0]!.elems.any fun
    | .tok t => t.kind == .other && (t.text == "|" || t.text == "//")
    | _ => false)
  let isLetHaveBlock := !items.isEmpty && (match firstNonCommentTok items[0]!.elems with
    | some t => t.text == "let" || t.text == "have" || t.text == "letI" || t.text == "haveI"
    | none => false)
  let allowTrail := hadSemi && !isSetBuilder && !isLetHaveBlock
  let mut out := "{\n"
  let mut inLetChain := false
  for idx in [0:items.size] do
    let it := items[idx]!
    let isLast := idx + 1 == items.size
    let itemLevel :=
      if inLetChain then level + 2
      else level + 1

    if idx > 0 && !inLetChain && it.blankBefore then
      out := out ++ mkIndent cfg itemLevel ++ "\n"

    let startsDefLet := (findDefLetBreak it.elems).isSome
    let needSemi := !isLast || isStructBody
    out := out ++ formatItem cfg blockChars itemLevel it.elems needSemi isStructBody allowTrail ++ "\n"

    if startsDefLet then
      inLetChain := true
    else if inLetChain then
      if !itemStartsWithLetOrHave it.elems then
        inLetChain := false

  for c in trailingComments do
    out := out ++ mkIndent cfg (level + 1) ++ c.text ++ "\n"

  out := out ++ mkIndent cfg level ++ "}"
  out

end

/-- Format a BlockLean source file, reformatting only the top-level `module { ... };` / `{ ... }` block. -/
def formatSource (cfg : Config) (rawSrc : String) : String :=
  let src := rawSrc.crlfToLf
  match findTopLevelBlockSpan src with
  | none => src
  | some (lo, openPos, hi) =>
    let cs := src.toList.toArray
    let prefixStr := sliceChars cs 0 lo
    let blockStr := sliceChars cs openPos hi
    let suffixStr := sliceChars cs hi cs.size
    let blockChars := blockStr.toList.toArray
    let toks := tokenize blockStr
    if toks.isEmpty || toks[0]!.kind != .openBlock then
      src
    else
      let (items, trail, _, _, _) := parseBlock toks 1
      let formatted := "module " ++ formatBlock cfg blockChars 0 items trail false ++ ";"
      let trimmedSuffix := suffixStr.trimAsciiEnd.toString
      let tail := if trimmedSuffix.isEmpty then "\n" else trimmedSuffix ++ "\n"
      prefixStr ++ formatted ++ tail

end BlockFmt

def main (args : List String) : IO Unit := do
  match args with
  | ["--batch-file", manifest] =>
    let lines := (← IO.FS.readFile ⟨manifest⟩).crlfToLf.splitOn "\n"
    let mut ok := 0
    let mut fail := 0
    for line in lines do
      let parts := line.splitOn "\t"
      if parts.length == 2 then
        let inp := parts[0]!.trimAscii.toString
        let outp := parts[1]!.trimAscii.toString
        if !inp.isEmpty && !outp.isEmpty then
          try
            let src ← IO.FS.readFile ⟨inp⟩
            let out := BlockFmt.formatSource {} src
            IO.FS.writeFile ⟨outp⟩ out
            ok := ok + 1
          catch e =>
            IO.eprintln s!"[fmt-error] {inp}: {e}"
            fail := fail + 1
    IO.println s!"blockfmt batch done: ok={ok}, fail={fail}"
  | [inp] =>
    let src ← IO.FS.readFile ⟨inp⟩
    IO.print (BlockFmt.formatSource {} src)
  | [inp, outp] =>
    let src ← IO.FS.readFile ⟨inp⟩
    let out := BlockFmt.formatSource {} src
    IO.FS.writeFile ⟨outp⟩ out
    IO.println s!"Formatted: {outp}"
  | _ =>
    IO.println "Usage: lean --run blockfmt.lean [--batch-file <manifest.tsv>] <input.lean> [output.lean]"
