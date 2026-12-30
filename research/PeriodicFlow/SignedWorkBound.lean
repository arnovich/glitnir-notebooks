import PeriodicFlow.IntegratingFactor
import PeriodicFlow.QuadraticEstimate
import PeriodicFlow.SignedRate

/-! A bound U on every signed prefix bounds the squared increase in the
Fourier budget by a constant times exp U times the actual local loss. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def twiceConstant (Z : Spectrum) (A : ℝ) :=
  4000000 * (1 + mass (velocity frequency Z)^2) *
    Real.exp ((500000 + 4*A) * (mass Z^2/2))

variable {n : ℕ} {T A U s t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

/-- One prefix bound for the full trajectory pays for the fourth moment
integral, independently of the cutoff. -/
theorem twice_drain (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (ht : 0 ≤ T)
    (ha : 0 ≤ A) (cap : ∀ t ∈ Icc (0:ℝ) T, triPrefix (2^n) z A t ≤ U) :
    2000000 * (∫ r in (0:ℝ)..T, residenceViscosity (2^n) z r) ≤
      twiceConstant Z A * Real.exp U := by
  let N := (2:ℝ)^n
  let C := 500000 + 4*A
  let f := fun t => triPrefixRate N z A t + C * viscRate N z t
  have cf : ContinuousOn f (Icc 0 T) :=
    (tri_prefix_cont cut A).add (continuousOn_const.mul (visc_rate_cont cut))
  have caps (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
      (∫ t in (0:ℝ)..r, f t) ≤ U + C * (mass Z^2/2) := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) hr.2
    have a := ((tri_prefix_cont cut A).mono sub).intervalIntegrable_of_Icc (μ := volume) hr.1
    have b := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) hr.1
    unfold f
    rw [intervalIntegral.integral_add a (b.const_mul C),intervalIntegral.integral_const_mul]
    exact add_le_add (cap r hr) (mul_le_mul_of_nonneg_left
      (show viscLoss N z r ≤ mass Z^2/2 by
        unfold N
        linarith only [visc_loss_bound cut data (by positivity) hr]) (by unfold C; positivity))
  have cv : ContinuousOn (fun t => 2 * (residenceTransfer N z t - residenceViscosity N z t))
      (Icc 0 T) := continuousOn_const.mul (residence_cont cut)
  have pay := twice_factor ht (visc_rate_cont cut) cv (twice_visc_cont cut) cf
    (fun _ hr => residence_deriv cut hr) (fun _ _ => visc_rate_nonneg _ _ _)
    (fun _ _ => rise_viscosity_nonneg _ _ _) (fun _ hr => twice_rate cut data hr ha) caps
  have upper := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (transit_initial cut data))
      (by norm_num : (0:ℝ) ≤ 2)) (Real.exp_pos (U + C * (mass Z^2/2))).le
  refine (mul_le_mul_of_nonneg_left (pay.trans upper) (by norm_num : (0:ℝ) ≤ 2000000)).trans_eq ?_
  unfold twiceConstant C
  rw [Real.exp_add]
  ring

theorem twice_bound (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 ≤ A)
    (cap : ∀ r ∈ Icc (0:ℝ) T, triPrefix (2^n) z A r ≤ U) :
    (logBudget z t - logBudget z s)^2 ≤ twiceConstant Z A * Real.exp U *
      (viscLoss (2^n) z t - viscLoss (2^n) z s) := by
  have pos : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] residenceViscosity (2^n) z :=
    ae_of_all _ (fun _ => rise_viscosity_nonneg _ _ _)
  have whole := hs.trans (st.trans ht)
  have sub := intervalIntegral.integral_mono_interval hs st ht pos
    ((twice_visc_cont cut).intervalIntegrable_of_Icc whole)
  have high := (mul_le_mul_of_nonneg_left sub (by norm_num : (0:ℝ) ≤ 2000000)).trans
    (twice_drain cut data whole ha cap)
  refine (twice_product cut hs st ht).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right high (sub_nonneg.mpr (visc_loss_mono cut hs st ht))

end PeriodicFlow

/-! Any finite family of ordered, disjoint time windows shares the same
fourth-moment allowance. Touching endpoints and empty windows are allowed. -/
namespace PeriodicFlow
open Set MeasureTheory

/-- The normalized cost is zero if viscous loss vanishes. In that case
`twice_product` forces the budget increment itself to be zero. -/
theorem twice_batch {n m : ℕ} {T A U : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (ha : 0 ≤ A)
    (cap : ∀ t ∈ Icc (0:ℝ) T, triPrefix (2^n) z A t ≤ U)
    (a b : ℕ → ℝ) (points : ∀ i ≤ m, a i ∈ Icc (0:ℝ) T)
    (step : ∀ i < m, a i ≤ b i ∧ b i ≤ a (i+1)) :
    (∑ i ∈ Finset.range m, (logBudget z (b i) - logBudget z (a i))^2 /
       (viscLoss (2^n) z (b i) - viscLoss (2^n) z (a i))) ≤
        twiceConstant Z A * Real.exp U := by
  let F := fun t => 2000000 * (∫ r in (0:ℝ)..t, residenceViscosity (2^n) z r)
  have c := twice_visc_cont cut
  have span {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
      F t - F s = 2000000 * (∫ r in s..t, residenceViscosity (2^n) z r) := by
    unfold F
    rw [← mul_sub,intervalIntegral.integral_interval_sub_left
      ((c.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
      ((c.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)]
  have mono {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) : F s ≤ F t := by
    rw [← sub_nonneg,span hs st ht]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg st (fun _ _ => rise_viscosity_nonneg _ _ _))
  have start := points 0 (Nat.zero_le m)
  have last := points m le_rfl
  have nn : 0 ≤ F (a 0) := by simpa [F] using mono le_rfl start.1 start.2
  have bound := (sub_le_self (F (a m)) nn).trans ((mono last.1 last.2 le_rfl).trans
    (twice_drain cut data (last.1.trans last.2) ha cap))
  have telescopes : (∑ i ∈ Finset.range m, (F (a (i+1)) - F (a i))) ≤
      twiceConstant Z A * Real.exp U := by
    rw [Finset.sum_range_sub (fun i => F (a i))]
    exact bound
  refine le_trans ?_ telescopes
  refine Finset.sum_le_sum fun i mem => ?_
  have hi := Finset.mem_range.mp mem
  obtain ⟨st, gap⟩ := step i hi
  have hs := (points i hi.le).1
  have next := (points (i+1) hi).2
  have ht := gap.trans next
  have loss := sub_nonneg.mpr (visc_loss_mono cut hs st ht)
  refine le_trans ?_ (sub_le_sub (mono (hs.trans st) gap next) (le_refl (F (a i))))
  rcases loss.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact sub_nonneg.mpr (mono hs st ht)
  rw [div_le_iff₀ h, span hs st ht, mul_right_comm]
  exact twice_product cut hs st ht

end PeriodicFlow
