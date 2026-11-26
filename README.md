# BlockLean — Block-style Dialect Toolkit for Lean 4

> 中文版本：[README.zh-CN.md](README.zh-CN.md)

Rewrite Lean 4's layout-sensitive syntax (structure carried by indentation) in an
explicit `{ }` block + semicolon style. Three tools:

| Tool | File | Purpose |
|---|---|---|
| **Adapter** | [Block.lean](Block.lean) | Reusable module: `import Block`, then write the block dialect directly |
| **One-shot normalizer** | [blocknorm.lean](blocknorm.lean) | Automatically converts a layout-style `.lean` file to the block dialect |
| **Formatter** | [blockfmt.lean](blockfmt.lean) | Reformats line breaks, whitespace, and 4-space K&R indentation for block-dialect files |

Requirements: Lean 4.36.0 (other versions untested).

The dialect uses **no keyword suffixes**: forms like `match e with { ... }` coexist
with the native forms automatically. The parser dispatches on longest match — the
block form consumes more and wins; the native form is the automatic fallback.

## Adapter usage

```sh
lean -o Block.olean Block.lean      # build the .olean once
lean your_file.lean                 # make sure LEAN_PATH points at this directory (containing Block.olean)
```

Then `import Block` in your file to use:

| Dialect syntax | Layout-sensitive form it replaces |
|---|---|
| `module { c1; c2; ... };` | top-level command sequence (bare `{ ... }` also accepted) |
| `namespace N { ... }` / `section N { ... }` | `namespace ... end` |
| `mutual { ... }` | `mutual ... end` |
| `match e with { p => e; ... }` | `match ... with \| ...` |
| `fun { p => e; ... }` | `fun \| ...` |
| `by { t1; t2; ... }` | `by` tactic block |
| `{ x := v; y := w; }` | struct instance `{ x := v, y := w }` (commas) |
| `structure S where { x : T; ...; }` | `structure` fields |
| `{ let x := e; ...; body; }` | `let` / `have` local binding blocks |

Natively layout-free, use as-is: `do { ...; ... }`, `let x := e; ...`,
`if c then { ... } else { ... }`, `for ... do { ... }`, inductive `|` alternatives.

Notes:

- All dialect syntax is parsed with `sepBy` separators or turned into ASTs by
  macros, so it is **completely indentation-independent**;
- items inside `do { }` **must be separated by `;`** (otherwise adjacent items
  merge into a single application);
- native `by { }` and struct literals `{ }` still enforce column checks (each
  element's column ≥ first element's column) — the dialect `;` forms are
  column-free and win longest-match whenever the native form would fail;
- native spellings stay untouched: `fun { x } => ...` (implicit binders),
  `structure S where { x : Nat }` (implicit fields), `{ x := 1, y := 2 }`
  (comma literals) all keep their original meaning;
- **a single-field `structure` block must end with `;`** (`structure S where
  { x : Nat; }`) — without it, `{ x : Nat }` is the native implicit-field form
  (deliberately preserved);
- in `match e with { ... }` the discriminator must be a plain term
  (`match h : e with` is not supported by the dialect form).

A hand-written example lives in [examples/dialect_demo.lean](examples/dialect_demo.lean)
(arbitrary indentation, comments anywhere; all 7 `#eval`s produce correct results).

## One-shot normalizer usage

```sh
lean --run blocknorm.lean <input.lean> [output.lean]
# default output: <input>.block.lean
```

## Formatter usage

```sh
lean --run blockfmt.lean <input.lean> [output.lean]
# prints to stdout when output.lean is omitted
```

Reformats top-level `module { ... };` (and legacy `{ ... }`) blocks with 4-space
indentation, K&R/1TBS blocks (`{` on the same line, `} else {` on the same line),
trailing semicolons, inline short struct literals / `by { rfl }`, and indented
blank lines while preserving comments and header imports/preambles.

Algorithm: parse the whole file into a syntax tree → **insertion-only text
rewriting** (insert `{ }`/`;` at token boundaries, replace a handful of keyword
tokens such as `where`/`|`/`end`) → original text and comments preserved byte
for byte. No token's column is ever moved, and explicit separators only relax
parsing constraints, so the conversion is **semantics-preserving**.

Conversion table:

* top-level command sequence → `{ c1; c2; ... }`
* `namespace N ... end` → `namespace N { ... }` (same for `section`)
* `mutual ... end` → `mutual { ... }`
* `do` layout blocks → native `do { ...; ... }`
* `by` tactic blocks → `by { ...; ... }`
* `match`/`fun` alternatives → `match e with { ... }` / `fun { ... }`
* `where` struct instances → `:= { x := v; ... }`
* `structure` fields → `structure S where { x : T; ...; }`
* equation definitions `def f : T | p => e` → `def f : T := fun { p => e }`
* `let`/`have` layout chains → semicolon form

The output file is self-contained (the dialect preamble is inlined; only
`import Lean` is needed) and compiles directly with `lean output.lean`.

Constructs that cannot be safely converted produce a warning and are kept as-is
(still layout-sensitive): letRec/`where` clauses, computedField, `structure`
with `extends`/`deriving`/default values, alternatives with or-patterns,
`match h : e` discriminants. The input file's own imports (including third-party
notation) are supported: the parser environment is built from the header imports.

## Verification

* [examples/standard_demo.lean](examples/standard_demo.lean) (standard layout
  style) converts with the normalizer and compiles with zero errors; 8 appended
  `#eval`s produce byte-identical output to the original file;
* dialect and native spellings coexist: native `match`/`fun`/`by`/comma
  literals/`where`/implicit binders/implicit fields all verified unchanged
  alongside the dialect forms;
* the layout-free properties were verified with compiler probes (misindented
  columns, semicolons at line starts, interleaved comments all pass).
