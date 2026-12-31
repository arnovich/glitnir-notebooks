import SAIF.Routes

/-! # The initial and waiting regions

The ordering of the radii is D,V,U,W,S. The waiting center is a rational
reference point. It need not solve the balance equations exactly.
-/

namespace SAIF.Tube

private def micro (n : ℕ) : Ball := ⟨Nat.mul n 1000000000000, 0, 0⟩
private def fine (n : ℕ) : Ball := ⟨Nat.mul n 100000000000, 0, 0⟩
private def tiny : Ball := ⟨100000000,0,0⟩

private def pre (d v u w : ℕ) : Row Ball :=
  ![micro d, micro v, micro u, micro w, tiny]

def trimmed (f : Bool) (x : Box) : Row Ball :=
  fun i => x.radius i - (if !f && i == 4 then ⟨100000,0,0⟩ else ⟨1000000000,0,0⟩)

def cold : Box := ⟨fun _ => milli 0, pre 1 1 1 1⟩

def waiting : Box :=
  ⟨![fine 19264163, fine 19264163, fine 24527911, fine 943974, fine 0],
    ![micro 5000, micro 800, micro 320, micro 15, ⟨1000000000,0,0⟩]⟩

end SAIF.Tube
