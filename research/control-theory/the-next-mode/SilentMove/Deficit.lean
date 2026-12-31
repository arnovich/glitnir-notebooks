import SilentMove.Comb
import SilentMove.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # Exact loss of distance and uniqueness of the fastest command

The signed final positions pay for any extra distance. Away from the switching
points the weight charges a strictly positive price for a change in velocity.
All comparisons use the same physical time and the same speed ceiling.
-/
noncomputable section
namespace SilentMove
open Real MeasureTheory Set

def duration (a : ℝ) := turn - 2*a

def penalty (n : ℕ) (a : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  |comb n (n*a) t - u t| * |weight n a t|

variable {u : ℝ → ℝ} {a : ℝ} {n : ℕ}

theorem matching (hn : 0 < n) (hp : (n:ℝ)*a ≤ π) :
    Command (duration a) (comb n (n*a)) := by
  have he : turn - 2*((n:ℝ)*a)/n = duration a := by
    unfold duration
    field_simp
  rw [← he]
  exact comb_admitted hn hp

theorem pointwise (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π)
    (hu : Command (duration a) u) {t : ℝ} (ht : t ∈ Icc 0 turn) :
    penalty n a u t = comb n (n*a) t * weight n a t - u t * weight n a t := by
  by_cases hm : t ∈ Ioo (π-duration a/2) (π+duration a/2)
  · have hlt : a < π := by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
    have hs : cos t < cos a := by
      apply (gate_open ht ha.le hlt.le).mpr
      unfold duration turn at *
      constructor <;> linarith [hm.1,hm.2]
    have he := factor hn a t
    have hc := sub_pos.mpr hs
    have hsin := sin_pos_of_pos_of_lt_pi ha hlt
    rw [penalty,← sub_mul]
    unfold comb gate
    split
    · rename_i h
      have hw : 0 < weight n a t := by
        apply pos_of_mul_pos_right _ hc.le
        rw [he]
        exact mul_pos hsin (sub_pos.mpr h)
      rw [abs_of_nonneg (sub_nonneg.mpr (hu.bounded t ht).2),abs_of_pos hw]
    · rename_i h
      have hw : weight n a t ≤ 0 := by
        apply nonpos_of_mul_nonpos_right _ hc
        rw [he]
        exact mul_nonpos_of_nonneg_of_nonpos hsin.le (sub_nonpos.mpr (le_of_not_gt h))
      rw [abs_of_nonpos (sub_nonpos.mpr (hu.bounded t ht).1),abs_of_nonpos hw,neg_mul_neg]
  · simp [penalty,hu.idle t ht hm,(matching hn hp.le).idle t ht hm]

theorem penalty_int (hn : 0 < n) (hp : (n:ℝ)*a < π) (hu : Command (duration a) u) :
    IntegrableSpeed (penalty n a u) :=
  ((matching hn hp.le).integrable.sub hu.integrable).abs.mul_continuousOn
    (continuous_weight n a).abs.continuousOn

/-- This identity does not require the command to be quiet. -/
theorem deficit (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π)
    (hu : Command (duration a) u) :
    (∫ t in (0:ℝ)..turn, penalty n a u t) =
      sin (n*a) * (turn - 2*(n*a) - distance u) - leakage n a u := by
  have hv := (matching hn hp.le).integrable
  have hw := (continuous_weight n a).continuousOn (s := window)
  rw [intervalIntegral.integral_congr (g := fun t =>
      comb n (n*a) t * weight n a t - u t * weight n a t) (by
        rw [uIcc_of_le two_pi_pos.le]; exact fun _ ht => pointwise hn ha hp hu ht),
    intervalIntegral.integral_sub (hv.mul_continuousOn hw) (hu.integrable.mul_continuousOn hw),
    weighted_integral hv, weighted_integral hu.integrable,
    comb_distance hn (by positivity) hp.le, silent_leakage hv (comb_quiet hn hp.le)]
  ring

end SilentMove
