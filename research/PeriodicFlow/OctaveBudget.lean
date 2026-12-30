import PeriodicFlow.OctaveExchange
import PeriodicFlow.OctaveJoint

/-! The optimized joint estimate in terms of actual signed pair exchanges.
The starting time v can be chosen before the integration window. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T A v s t L H : ℝ}

theorem octave_cost_nonneg (cut : LogCut (2^n) T Z u f)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) {R : ℝ} (hr : 0 < R) :
    0 ≤ octaveCost (2^n) u R s t := by
  refine le_trans (intervalIntegral.integral_nonneg st ?_) (octave_exposure cut hs st ht hr)
  intro x _
  refine mul_nonneg (le_max_left _ _) (Finset.sum_nonneg fun k _ => ?_)
  split
  · exact mul_nonneg (frequency_nonneg _) (sq_nonneg _)
  · exact le_rfl

theorem octave_signed_upper (rule : OctaveJointRule) (tangent : OctaveTangentRule)
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (hv : 0 ≤ v) (vs : v ≤ s)
    (st : s ≤ t) (ht : t ≤ T) (hl : 0 < L) (ha : 0 ≤ A)
    (quiet : ∀ R : ℝ, L ≤ R → criticalBand (2^n) R (2*R) u v ≤ octaveFloor) :
    let S := 16384000000*octaveExchange (2^n) u L H v s t
    let J := jointExcess (2^n) u (octavePeak (2^n) u L H) A s t
    0 ≤ S ∧ J * (t-s+S) ≤ 2000000*A^3*(t-s)*S ∧ J ≤ 2000000*A^3*S := by
  let S := 16384000000*octaveExchange (2^n) u L H v s t
  let C := 16384000000*∑ j ∈ octaveGrid L H, octaveCost (2^n) u (2^j*L) s t
  let k := 2000000*A^3
  let J := jointExcess (2^n) u (octavePeak (2^n) u L H) A s t
  have hs := hv.trans vs
  have pos : 0 ≤ C :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      octave_cost_nonneg cut hs st ht (by positivity))
  have mem : C ≤ S := by
    unfold C S
    rw [← octave_exchange cut data hv vs st ht L H]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
    exact octave_memory_bound cut hv vs st ht (by positivity)
      (quiet _ (le_mul_of_one_le_left hl.le (one_le_pow₀ (by norm_num))))
  obtain ⟨opt,simple⟩ := octave_joint_upper (H := H) rule tangent cut hs st ht hl ha
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨pos.trans mem,?_,simple.trans (mul_le_mul_of_nonneg_left mem hk)⟩
  have bound : J ≤ k*(t-s) := by
    rcases st.eq_or_lt with rfl|strict
    · simp [J,jointExcess]
    have hp : 0 < t-s := sub_pos.mpr strict
    apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hp pos)
    exact opt.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hp.le) (mul_nonneg hk hp.le))
  change J*(t-s+C) ≤ k*(t-s)*C at opt
  change J*(t-s+S) ≤ k*(t-s)*S
  linarith only [opt,mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr mem)]

theorem octave_signed_budget (rule : OctaveJointRule) (tangent : OctaveTangentRule)
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (hv : 0 ≤ v) (vs : v ≤ s)
    (st : s ≤ t) (ht : t ≤ T) (hl : 0 < L) (ha : 0 ≤ A)
    (quiet : ∀ R : ℝ, L ≤ R → criticalBand (2^n) R (2*R) u v ≤ octaveFloor)
    (cap : 16384000000*octaveExchange (2^n) u L H v s t *
      (2000000*A^2*(t-s) - 1) ≤ t-s) :
    jointExcess (2^n) u (octavePeak (2^n) u L H) A s t ≤ A := by
  rcases st.eq_or_lt with rfl|strict
  · simpa only [jointExcess,intervalIntegral.integral_same] using ha
  obtain ⟨pos,opt,_⟩ := octave_signed_upper (H := H) rule tangent cut data hv vs st ht hl ha quiet
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg (sub_pos.mpr strict) pos)
  exact opt.trans (by linarith only [mul_le_mul_of_nonneg_left cap ha])

end PeriodicFlow
