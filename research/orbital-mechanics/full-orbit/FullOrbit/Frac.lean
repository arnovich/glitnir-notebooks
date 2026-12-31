import FullOrbit.Group
import FullOrbit.Pad

/-! Rational coefficients with a common denominator for each polynomial.
Using the least common multiple keeps the digit width small. -/
namespace FullOrbit.Pack

structure Frac where
  num : Code
  den : ℕ

namespace Frac

def add (G : Grid) (a b : Frac) : Frac :=
  let d := max a.num.d b.num.d
  let g := a.den.gcd b.den
  ⟨(Code.lift G a.num d (b.den/g)).plus (Code.lift G b.num d (a.den/g)),a.den*(b.den/g)⟩
def neg (a : Frac) := Frac.mk a.num.neg a.den
def mul (a b : Frac) := Frac.mk (a.num.times b.num) (a.den * b.den)
def div (a : Frac) (n : ℕ) := Frac.mk a.num (a.den * n)
def pow (a : Frac) (n : ℕ) := Frac.mk (a.num.pow n) (a.den ^ n)
def constant (n : ℕ) := Frac.mk (Code.const n) 1
def axis (G : Grid) (d : Dim) (a b : ℕ) := Frac.mk (Code.axis G d a b) 1000

def Ok (G : Grid) (t : Point) (a : Frac) (x : ℝ) : Prop :=
  Sound G t a.num (x*a.den)

variable {G : Grid} {t : Point} {a b : Frac} {x y : ℝ}

theorem Ok.positive (h : Ok G t a x) (v : valid G a.num = true) : 0 < x :=
  pos_of_mul_pos_left (Sound.positive h v) (Nat.cast_nonneg _)

lemma Ok.add (ha : Ok G t a x) (hb : Ok G t b y) : Ok G t (add G a b) (x+y) := by
  let d := max a.num.d b.num.d
  let g := a.den.gcd b.den
  have he : b.den * (a.den/g) = a.den * (b.den/g) := by
    have e := Nat.div_mul_cancel (Nat.gcd_dvd_left a.den b.den)
    have f := Nat.div_mul_cancel (Nat.gcd_dvd_right a.den b.den)
    calc
      _ = (b.den/g*g)*(a.den/g) := congrArg (· * (a.den/g)) f.symm
      _ = (a.den/g*g)*(b.den/g) := by ring
      _ = _ := congrArg (· * (b.den/g)) e
  have hh := (Sound.lift ha d (b.den/g)).plus (Sound.lift hb d (a.den/g))
    ((Code.lift_degree _ _ _ _ (Dim.le_left _ _)).trans
      (Code.lift_degree _ _ _ _ (Dim.le_right _ _)).symm)
  rw [mul_assoc,mul_assoc y,← Nat.cast_mul,← Nat.cast_mul,he,← add_mul] at hh
  exact hh

lemma Ok.neg (h : Ok G t a x) : Ok G t a.neg (-x) := by
  simpa only [Ok,Frac.neg,neg_mul] using Sound.neg h

lemma Ok.mul (ha : Ok G t a x) (hb : Ok G t b y) : Ok G t (a.mul b) (x*y) := by
  unfold Ok Frac.mul
  simp only [Nat.cast_mul]
  rw [mul_mul_mul_comm]
  exact Sound.times ha hb

lemma Ok.div (ha : Ok G t a x) {n : ℕ} (hn : 0 < n) :
    Ok G t (a.div n) (x / n) := by
  unfold Ok Frac.div
  simp only [Nat.cast_mul]
  rw [mul_comm (a.den : ℝ),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact ha

lemma Ok.pow (h : Ok G t a x) (n : ℕ) : Ok G t (a.pow n) (x^n) := by
  simpa only [Ok,Frac.pow,Nat.cast_pow,mul_pow] using Sound.pow h n

lemma Ok.constant (G : Grid) (t : Point) (n : ℕ) : Ok G t (constant n) n := by
  simpa [Ok,Frac.constant] using Sound.const G t n

end Frac
end FullOrbit.Pack
