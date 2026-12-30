import PeriodicFlow.BandCross
import PeriodicFlow.PeakProjection

/-! A fine reference path may be compared back to a coarser one on
prefixes with controlled amplitude. Pick the moment order once, large
enough to pay for the exponential in the budget comparison. -/
namespace PeriodicFlow
open Filter Set

private theorem peak_small {A B C S : ℝ} {k p : ℕ} (order : Real.exp (A/2+2) ≤ 2^p)
    (hs : 0 ≤ S) (bound : B ≤ 2*A*k)
    (seed : ((2:ℝ)^p)^k * S ≤ C*((k:ℝ)+1))
    (late : C * (8*Real.exp (1/8)) < Real.exp k) :
    S * (8 * Real.exp (B/4+1/8) - 6) < 1 := by
  have cmp : 8 * Real.exp (B/4+1/8) - 6 ≤ 8 * Real.exp (A*k/2+1/8) := by
    have le := Real.exp_le_exp.mpr (show B/4+1/8 ≤ A*k/2+1/8 by linarith only [bound])
    linarith only [le]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((2:ℝ)^p)^k by positivity)
  rw [← mul_assoc,mul_one]
  calc
    _ ≤ ((2:ℝ)^p)^k * S * (8 * Real.exp (A*k/2+1/8)) :=
      mul_le_mul_of_nonneg_left cmp (by positivity)
    _ ≤ C*((k:ℝ)+1) * (8 * Real.exp (A*k/2+1/8)) :=
      mul_le_mul_of_nonneg_right seed (by positivity)
    _ = C * (8 * Real.exp (1/8)) * ((k:ℝ)+1) * Real.exp (A*k/2) := by
      rw [Real.exp_add]
      ring
    _ < Real.exp k * Real.exp k * Real.exp (A*k/2) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right late (by positivity) |>.trans_le
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)) (Real.exp_pos _)
    _ = Real.exp ((k:ℝ)*(A/2+2)) := by
      rw [← Real.exp_add,← Real.exp_add]
      ring_nf
    _ ≤ ((2:ℝ)^p)^k := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le order k

private theorem peak_scale {A B X Y S : ℝ} {D k p : ℕ}
    (ha : 0 < A) (hx : 0 ≤ X) (hy : 0 ≤ Y) (bound : B ≤ 2*A*k)
    (seed : ((2:ℝ)^((D+1)*k))^p * S ≤ 2*X + Y * (2^(D*k))^p * B) :
    ((2:ℝ)^p)^k * S ≤ (2*X + Y*(2*A))*((k:ℝ)+1) := by
  let L := (2:ℝ)^(D*k)
  have hl : 1 ≤ L^p := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have pos := zero_lt_one.trans_le hl
  have eq : L^p * ((2:ℝ)^p)^k = ((2:ℝ)^((D+1)*k))^p := by
    unfold L
    rw [← pow_mul (2:ℝ) p k,Nat.mul_comm p k,pow_mul (2:ℝ) k p,← mul_pow,
      ← pow_add,Nat.add_mul,one_mul]
  have first : 2*X ≤ L^p*(2*X)*((k:ℝ)+1) :=
    (le_mul_of_one_le_left (by positivity) hl).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  have second := mul_le_mul_of_nonneg_left
    (show B ≤ 2*A*((k:ℝ)+1) by linarith only [ha,bound]) (mul_nonneg hy pos.le)
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,eq]
  refine seed.trans ?_
  change 2*X + Y * L^p * B ≤ _
  linarith only [first,second]

/-- At fixed D and A, a k-step separation between the peak amplitude
scale and the coarser cutoff gives a budget error below one, uniformly
in the larger cutoff and observation time. -/
theorem peak_close {Z : Spectrum} (data : PhysicalData Z) (D : ℕ) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {t : ℝ} {u f z g : ℝ → Spectrum},
      (D+1)*k ≤ n → LogCut (2^n) t Z u f → LogCut (2^((D+1)*k)) t Z z g →
      0 ≤ t → logBudget u t ≤ 2*A*k → (∀ s ∈ Icc (0:ℝ) t, logSize u s ≤ 2^(D*k)) →
      |logBudget z t - logBudget u t| < 1 := by
  have powers := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨p,hp⟩ := (powers.eventually_gt_atTop (Real.exp (A/2+2))).exists
  let C := 2 * peakMoment p (inverseWeight Z) + peakFactor p * (2*A)
  have large := Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [large.eventually_gt_atTop (C * (8*Real.exp (1/8)))] with k hk
  intro n t u f z g nested fine coarse ht budget cap
  have seed := peak_seed fine data p (by positivity : (0:ℝ) < 2^((D+1)*k))
    (pow_le_pow_right₀ (by norm_num) nested) ht cap
  have scaled := peak_scale ha (peak_moment_nonneg p (inverseWeight Z))
    (by unfold peakFactor; positivity : 0 ≤ peakFactor p) budget seed
  exact band_cross fine coarse ht zero_lt_one
    (peak_small hp.le (band_seed_nonneg _ _ _ _ ht) budget scaled hk)

end PeriodicFlow
