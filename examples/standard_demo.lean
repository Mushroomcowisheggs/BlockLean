-- Standard layout-sensitive Lean test file for blocknorm.

namespace Geo

structure Point where
  x : Nat
  y : Nat

def origin : Point where
  x := 0
  y := 0

def shift (p : Point) (dx dy : Nat) : Point where
  x := p.x + dx
  y := p.y + dy

def manhattan (p q : Point) : Nat :=
  let dx := if p.x ≥ q.x then p.x - q.x else q.x - p.x
  let dy := if p.y ≥ q.y then p.y - q.y else q.y - p.y
  dx + dy

end Geo

section Work

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

def describe (n : Nat) : String :=
  match n with
  | 0 => "zero"
  | 1 => "one"
  | _ => "many"

def countdown : Nat → Nat := fun
  | 0 => 0
  | n + 1 => n

def sumTo (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [0, n] do
    -- accumulate loop body
    acc := acc + i
  pure acc

def classify (n : Nat) : IO Unit := do
  if n == 0 then
    IO.println "zero"
  else
    if n == 1 then
      IO.println "one"
    else
      IO.println "many"
  IO.println "done"

def four : Nat := by
  have h : 2 + 2 = 4 := by rfl
  exact 2 + 2

end Work
