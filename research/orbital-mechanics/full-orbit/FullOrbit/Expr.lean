import Mathlib.Tactic.FieldSimp
import FullOrbit.Frac

/-!
# Polynomial certificates over closed boxes

The interval endpoints are integers in thousandths. Each expression is
evaluated symbolically after the affine substitution into the unit cube.
The goal reduces to the sign of one packed integer.
-/
namespace FullOrbit.Pack
open Set

inductive E where
  | num (n : ℕ)
  | X | Y | Z
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  | neg (a : E)
  | div (a : E) (n : ℕ)
  | pow (a : E) (n : ℕ)

instance (n : ℕ) : OfNat E n := ⟨E.num n⟩
instance : Add E := ⟨E.add⟩
instance : Sub E := ⟨E.sub⟩
instance : Mul E := ⟨E.mul⟩
instance : Neg E := ⟨E.neg⟩
instance : HDiv E ℕ E := ⟨E.div⟩
instance : Pow E ℕ := ⟨E.pow⟩

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

namespace E
noncomputable def eval (x y z : ℝ) : E → ℝ
  | num n => n
  | X => x
  | Y => y
  | Z => z
  | add u v => eval x y z u + eval x y z v
  | sub u v => eval x y z u - eval x y z v
  | mul u v => eval x y z u * eval x y z v
  | neg u => -eval x y z u
  | div u n => eval x y z u / n
  | pow u n => eval x y z u ^ n

def compute (G : Grid) (B : Box) : E → Frac
  | num n => Frac.constant n
  | X => Frac.axis G dx B.a B.b
  | Y => Frac.axis G dy B.c B.d
  | Z => Frac.axis G dz B.e B.f
  | add u v => Frac.add G (compute G B u) (compute G B v)
  | sub u v => Frac.add G (compute G B u) (compute G B v).neg
  | mul u v => (compute G B u).mul (compute G B v)
  | neg u => (compute G B u).neg
  | div u n => if n = 0 then Frac.constant 0 else (compute G B u).div n
  | pow u n => (compute G B u).pow n

private lemma coord {a b : ℕ} {x : ℝ} (h : x ∈ Icc ((a:ℝ)/1000) ((b:ℝ)/1000)) :
    ∃ t ∈ Icc (0:ℝ) 1, (a:ℝ)*(1-t) + b*t = x*1000 := by
  obtain ⟨hl,hu⟩ := h
  rcases (show (a:ℝ) ≤ b by linarith).eq_or_lt with e|e
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by linarith⟩
  have hp := sub_pos.mpr e
  refine ⟨(x*1000-a)/(b-a),⟨div_nonneg (by linarith) hp.le,
    (div_le_one hp).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

lemma correct (G : Grid) (B : Box) (p : E) {x y z : ℝ}
    (hx : x ∈ Icc ((B.a:ℝ)/1000) ((B.b:ℝ)/1000))
    (hy : y ∈ Icc ((B.c:ℝ)/1000) ((B.d:ℝ)/1000))
    (hz : z ∈ Icc ((B.e:ℝ)/1000) ((B.f:ℝ)/1000))
    (h : valid G (compute G B p).num = true) : 0 < eval x y z p := by
  obtain ⟨u,hu,eu⟩ := coord hx
  obtain ⟨v,hv,ev⟩ := coord hy
  obtain ⟨w,hw,ew⟩ := coord hz
  let t : Point := ⟨u,v,w,hu,hv,hw⟩
  apply Frac.Ok.positive (t := t) _ h
  clear h
  induction p with
  | num n => exact Frac.Ok.constant G t n
  | X =>
    have e : B.a*(1-t.x) + B.b*t.x = x*(↑(1000:ℕ) : ℝ) := by simpa [t] using eu
    have h := Sound.alongX G t B.a B.b
    rw [e] at h
    exact h
  | Y =>
    have e : B.c*(1-t.y) + B.d*t.y = y*(↑(1000:ℕ) : ℝ) := by simpa [t] using ev
    have h := Sound.alongY G t B.c B.d
    rw [e] at h
    exact h
  | Z =>
    have e : B.e*(1-t.z) + B.f*t.z = z*(↑(1000:ℕ) : ℝ) := by simpa [t] using ew
    have h := Sound.alongZ G t B.e B.f
    rw [e] at h
    exact h
  | add a b ha hb => exact ha.add hb
  | sub a b ha hb =>
    rw [eval,sub_eq_add_neg]
    exact ha.add hb.neg
  | mul a b ha hb => exact ha.mul hb
  | neg a ha => exact ha.neg
  | div a n ha =>
    rw [eval,compute]
    split
    · subst n
      simp only [Nat.cast_zero,div_zero]
      simpa only [Nat.cast_zero] using Frac.Ok.constant G t 0
    exact ha.div (by omega)
  | pow a n ha => exact ha.pow n

end E
end FullOrbit.Pack
