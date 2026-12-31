import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import FullOrbit.FilterGoals

/-! A common remainder estimate for both trigonometric polynomials in the
angular tests. The polynomial and the exact rotation cancel through degree
eleven, leaving a single term in the derivative. -/

noncomputable section
namespace FullOrbit
open Set Real

namespace Approx

private def S (x : ℝ) :=
  x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800

private def C (x : ℝ) :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600

private lemma dS (x : ℝ) : HasDerivAt S (C x - x^12/479001600) x := by
  have d := hasDerivAt_id' x
  have dp (n : ℕ) (b : ℝ) := (d.pow n).div_const b
  convert ((((d.sub (dp 3 6)).add (dp 5 120)).sub (dp 7 5040)).add
    (dp 9 362880)).sub (dp 11 39916800) using 1
  · rfl
  unfold C
  norm_num
  ring

private lemma dC (x : ℝ) : HasDerivAt C (-S x) x := by
  have d := hasDerivAt_id' x
  have dp (n : ℕ) (b : ℝ) := (d.pow n).div_const b
  convert ((((((dp 2 2).const_sub 1).add (dp 4 24)).sub (dp 6 720)).add
    (dp 8 40320)).sub (dp 10 3628800)).add (dp 12 479001600) using 1
  · rfl
  unfold S
  norm_num
  ring

private def rotation (a x : ℝ) := S x * cos (a-x) + C x * sin (a-x)

private lemma drotation (a x : ℝ) :
    HasDerivAt (rotation a) (-(x^12/479001600)*cos (a-x)) x := by
  have d := (hasDerivAt_id' x).const_sub a
  convert ((dS x).mul d.cos).add ((dC x).mul d.sin) using 1
  · rfl
  ring

private def rem (x : ℝ) := x^13/6227020800

private lemma drem (x : ℝ) : HasDerivAt rem (x^12/479001600) x := by
  convert ((hasDerivAt_id' x).pow 13).div_const 6227020800 using 1
  · rfl
  norm_num
  ring

private lemma remainder (a x : ℝ) : |sin a - rotation a x| ≤ |rem x| := by
  have hp := monotone_of_hasDerivAt_nonneg (fun t => (drem t).add (drotation a t))
    (fun t => by
      have h := mul_nonneg (show 0 ≤ t^12/479001600 by positivity)
        (sub_nonneg.mpr (cos_le_one (a-t)))
      change (0:ℝ) ≤ _
      linarith only [h])
  have hm := monotone_of_hasDerivAt_nonneg (fun t => (drem t).sub (drotation a t))
    (fun t => by
      have h := mul_nonneg (show 0 ≤ t^12/479001600 by positivity)
        (sub_nonneg.mpr (neg_one_le_cos (a-t)))
      change (0:ℝ) ≤ _
      linarith only [h])
  have h₀ : rotation a 0 = sin a := by simp [rotation,S,C]
  have r₀ : rem 0 = 0 := by simp [rem]
  rw [abs_le]
  rcases le_total 0 x with h|h
  · have h₁ := hp h
    have h₂ := hm h
    simp only [Pi.add_apply,Pi.sub_apply,h₀,r₀] at h₁ h₂
    constructor <;> linarith [le_abs_self (rem x)]
  have h₁ := hp h
  have h₂ := hm h
  simp only [Pi.add_apply,Pi.sub_apply,h₀,r₀] at h₁ h₂
  constructor <;> linarith [neg_le_abs (rem x)]

private lemma bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) (6284/1000)) :
    |(t-π) - (t-31416/10000)| + |rem (t-31416/10000)| ≤ FilterGoals.err := by
  have hd : |(t-π) - (t-31416/10000)| ≤ 1/100000 := by
    rw [abs_le]
    constructor <;> linarith [pi_gt_d6,pi_lt_d6]
  have hx : |t-31416/10000| ≤ 3143/1000 := by
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2]
  rw [rem,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 6227020800)]
  apply (add_le_add hd (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hx 13) (by norm_num : (0:ℝ) ≤ 6227020800))).trans
  norm_num [FilterGoals.err]

private lemma sine_error {t : ℝ} (ht : t ∈ Icc (0:ℝ) (6284/1000)) :
    |sin t - FilterGoals.sine t| ≤ FilterGoals.err := by
  let x := t-31416/10000
  have h := remainder x x
  simp only [rotation,sub_self,cos_zero,sin_zero,mul_zero,add_zero,mul_one] at h
  have he : FilterGoals.sine t = -S x := by unfold FilterGoals.sine S x; ring
  have hh := (abs_sub_le (sin (t-π)) (sin x) (S x)).trans
    ((add_le_add (abs_sin_sub_sin_le _ _) h).trans (bounds ht))
  rw [sin_sub_pi,show -sin t-S x = -(sin t+S x) by ring,abs_neg] at hh
  rwa [he,sub_neg_eq_add]

private lemma kernel_error {t : ℝ} (ht : t ∈ Icc (0:ℝ) (6284/1000)) :
    |1-cos t - FilterGoals.kernel t| ≤ FilterGoals.err := by
  let x := t-31416/10000
  have h := remainder (x+π/2) x
  simp only [rotation,add_sub_cancel_left,sin_add_pi_div_two,cos_pi_div_two,sin_pi_div_two,
    mul_zero,zero_add,mul_one] at h
  have he : FilterGoals.kernel t = 1+C x := by unfold FilterGoals.kernel C x; ring
  have hh := (abs_sub_le (cos (t-π)) (cos x) (C x)).trans
    ((add_le_add (abs_cos_sub_cos_le _ _) h).trans (bounds ht))
  rw [cos_sub_pi] at hh
  rwa [he,show 1-cos t-(1+C x) = -cos t-C x by ring]

end Approx

theorem taylor : FilterGoals.Taylor :=
  ⟨fun _ ht => Approx.sine_error ht,fun _ ht => Approx.kernel_error ht⟩

end FullOrbit
