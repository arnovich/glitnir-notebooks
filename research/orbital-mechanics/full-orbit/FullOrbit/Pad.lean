import FullOrbit.Sound

/-! Raise the degree of a coordinate by multiplying by the identity
(1 - t) + t. This permits additions with unequal degree bounds. -/
namespace FullOrbit.Pack

def dx : Dim := ⟨1,0,0⟩
def dy : Dim := ⟨0,1,0⟩
def dz : Dim := ⟨0,0,1⟩

namespace Code
def pow (a : Code) (n : ℕ) : Code :=
  ⟨⟨a.d.x*n,a.d.y*n,a.d.z*n⟩,a.bound^n,a.value^n⟩

def axis (G : Grid) (d : Dim) (a b : ℕ) :=
  (atom G d 0 a).plus (atom G d d b)

def unit (G : Grid) (d : Dim) :=
  (((axis G dx 1 1).pow d.x).times ((axis G dy 1 1).pow d.y)).times
    ((axis G dz 1 1).pow d.z)

def lift (G : Grid) (a : Code) (d : Dim) (c : ℕ) :=
  a.times ((unit G (d - a.d)).times (const c))

lemma unit_degree (G : Grid) (d : Dim) : (unit G d).d = d := by
  apply Dim.ext <;> change _ + _ + _ = _ <;>
    simp [pow,axis,plus,atom,dx,dy,dz]

lemma lift_degree (G : Grid) (a : Code) (d : Dim) (c : ℕ) (h : a.d ≤ d) :
    (lift G a d c).d = d := by
  change a.d + ((unit G (d-a.d)).d + (0:Dim)) = d
  rw [unit_degree]
  exact Dim.up h
end Code

namespace Sound

variable {G : Grid} {t : Point} {x : ℝ} {a : Code}

lemma pow (h : Sound G t a x) (n : ℕ) : Sound G t (a.pow n) (x^n) := by
  induction n with
  | zero =>
    have e : a.pow 0 = Code.const 1 := by simp [Code.pow,Code.const]; rfl
    rw [e,pow_zero]
    simpa using const G t 1
  | succ n ih =>
    have e : a.pow (n+1) = (a.pow n).times a := by
      simp only [Code.pow,Code.times,pow_succ,Nat.mul_succ]
      rfl
    rw [e,pow_succ]
    exact ih.times h

lemma axis (G : Grid) (t : Point) (d : Dim) (a b : ℕ) :
    Sound G t (Code.axis G d a b) (a * t.val d 0 + b * t.val d d) :=
  (atom G t a (show (0:Dim) ≤ d from ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)).plus
    (atom G t b (show d ≤ d from ⟨le_rfl,le_rfl,le_rfl⟩)) rfl

lemma alongX (G : Grid) (t : Point) (a b : ℕ) :
    Sound G t (Code.axis G dx a b) (a*(1-t.x) + b*t.x) := by
  simpa [Point.val,Point.term,dx,show (0:Dim) = ⟨0,0,0⟩ from rfl] using axis G t dx a b

lemma alongY (G : Grid) (t : Point) (a b : ℕ) :
    Sound G t (Code.axis G dy a b) (a*(1-t.y) + b*t.y) := by
  simpa [Point.val,Point.term,dy,show (0:Dim) = ⟨0,0,0⟩ from rfl] using axis G t dy a b

lemma alongZ (G : Grid) (t : Point) (a b : ℕ) :
    Sound G t (Code.axis G dz a b) (a*(1-t.z) + b*t.z) := by
  simpa [Point.val,Point.term,dz,show (0:Dim) = ⟨0,0,0⟩ from rfl] using axis G t dz a b

lemma unit (G : Grid) (t : Point) (d : Dim) : Sound G t (Code.unit G d) 1 := by
  simpa [Code.unit] using (((alongX G t 1 1).pow d.x).times ((alongY G t 1 1).pow d.y)).times
    ((alongZ G t 1 1).pow d.z)

lemma lift (h : Sound G t a x) (d : Dim) (c : ℕ) :
    Sound G t (Code.lift G a d c) (x*c) := by
  simpa [Code.lift] using h.times ((unit G t (d-a.d)).times (const G t c))

end Sound
end FullOrbit.Pack
