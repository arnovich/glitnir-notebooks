import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An adapted phase for a positive oscillator arch

At slope ratio x = H'/H use a primitive of
min(1/(1+x²), 2/(3+x²)). The two rational functions agree at ±1.
The derivative along the arch is bounded below even if x is not monotone.
-/

noncomputable section
namespace HalfOrbit.Phase
open Real Set

/-- Glue two functions where both their values and derivatives agree. -/
private lemma join {f g f' g' : ℝ → ℝ} {a : ℝ}
    (df : ∀ t, HasDerivAt f (f' t) t) (dg : ∀ t, HasDerivAt g (g' t) t)
    (value : f a = g a) (slope : f' a = g' a) (x : ℝ) :
    HasDerivAt (fun t => if t ≤ a then f t else g t) (if x ≤ a then f' x else g' x) x := by
  rcases lt_trichotomy x a with h|rfl|h
  · rw [ite_eq_left h.le]
    apply (df x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    exact ite_eq_left (le_of_lt ht)
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Ici_union_Iic (a := x)]
    apply HasDerivWithinAt.union
    · rw [slope]
      apply (dg x).hasDerivWithinAt.congr
      · intro t ht
        rcases (show x ≤ t from ht).eq_or_lt with rfl|h
        · simpa only [ite_eq_left le_rfl]
        · exact ite_eq_right h.not_ge
      · simpa only [ite_eq_left le_rfl]
    · apply (df x).hasDerivWithinAt.congr
      · exact fun _ ht => ite_eq_left ht
      · exact ite_eq_left le_rfl
  · rw [ite_eq_right h.not_ge]
    apply (dg x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    exact ite_eq_right (not_le_of_gt ht)

def correction : ℝ := 2 / √3 * (π / 6) - π / 4

def angle (x : ℝ) : ℝ :=
  if x ≤ -1 then arctan x - correction
  else if x ≤ 1 then 2 / √3 * arctan (x / √3)
  else arctan x + correction

def slope (x : ℝ) : ℝ :=
  if x ≤ -1 then 1 / (1 + x^2)
  else if x ≤ 1 then 2 / (3 + x^2)
  else 1 / (1 + x^2)

private lemma inner (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 / √3 * arctan (t / √3)) (2 / (3 + x^2)) x := by
  convert (((hasDerivAt_id' x).div_const (√3)).arctan.const_mul (2 / √3)) using 1
  have hs : (√3)^2 = (3:ℝ) := sq_sqrt (by norm_num)
  field_simp
  nlinarith

lemma derivative (x : ℝ) : HasDerivAt angle (slope x) x := by
  have h := join (f' := fun t => 2 / (3 + t^2)) (g' := fun t => 1 / (1 + t^2))
    (a := 1) inner (fun t => (hasDerivAt_arctan t).add_const correction)
    (by simp only [one_div,arctan_inv_sqrt_three,arctan_one,correction]; ring) (by norm_num)
  apply join (f' := fun t => 1 / (1 + t^2)) (a := -1)
    (fun t => (hasDerivAt_arctan t).sub_const correction) h _ _ x
  · rw [ite_eq_left (by norm_num : (-1:ℝ) ≤ 1)]
    simp only [neg_div,arctan_neg,one_div,arctan_inv_sqrt_three,arctan_one,correction]
    ring
  · norm_num

/-- The derivative along the Riccati equation is at least -(1 + v/2). -/
lemma speed {A v : ℝ} (ma : A ≤ 1 + v) (mv : v ∈ Icc 0 2) (x : ℝ) :
    -(1 + v/2) ≤ slope x * (-(A + x^2)) := by
  have outer (hx : 1 ≤ x^2) : -(1 + v/2) ≤ 1 / (1 + x^2) * (-(A + x^2)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg mv.1 (sub_nonneg.mpr hx)]
  unfold slope
  split_ifs with h h'
  · exact outer (by nlinarith)
  · have hx : x^2 ≤ 1 := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr mv.2) (sub_nonneg.mpr hx)]
  · exact outer (by nlinarith)

end HalfOrbit.Phase
