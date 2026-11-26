import Block

-- Pure block-dialect demo: zero layout-sensitive syntax (arbitrary indentation, interleaved comments).
-- Build from repo root: lean -o Block.olean Block.lean && LEAN_PATH=. lean examples/dialect_demo.lean

module {
  structure Point where { x : Nat
    -- comment between fields
    ; y : Nat; };

  namespace Geometry {
    def origin : Point := { x := 0
      ; y := 0; };
    def shift (p : Point) (dx dy : Nat) : Point := { x := p.x + dx
      ; y := p.y + dy; };
  };

  mutual {
    def isEven : Nat → Bool := fun { 0 => true
      ; n + 1 => isOdd n; };
    def isOdd : Nat → Bool := fun { 0 => false
      ; n + 1 => isEven n; };
  };

  def describe (n : Nat) : String := match n with { 0 => "zero"
    ; 1 => "one"
    ; _ => "many"; };

  def pred : Nat → Nat := fun { 0 => 0
    ; n + 1 => n; };

  def demo : IO Unit := do {
    let mut x := 1;
    x := x + 1;
    IO.println s!"x = {x}";
    if x > 1 then { IO.println "big"; } else { IO.println "small"; };
    for i in [0, 1, 2] do {
      IO.println i;
    };
  };

  def four : Nat := by {
    have h : 2 + 2 = 4 := by { rfl };
    exact 2 + 2;
  };

  #eval demo;
  #eval describe 0;
  #eval describe 42;
  #eval isEven 4;
  #eval pred 7;
  #eval four;
  #eval Geometry.shift Geometry.origin 3 4;
};
