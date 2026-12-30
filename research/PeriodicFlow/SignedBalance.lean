import PeriodicFlow.LogPackStep
import PeriodicFlow.SignedTail

/-! The signed estimate charges the net work on a whole interval.
It keeps opposing contributions at different times in the same integral. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem signed_stock (N : ℝ) (u : ℝ → Spectrum) (t K : ℝ) :
    0 ≤ bandStock N u (signedRoot K) t ∧ bandStock N u (signedRoot K) t ≤ viscRate N u t := by
  refine ⟨Finset.sum_nonneg fun _ _ => by positivity,?_⟩
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [signed_root_sq]
  refine (signed_weight_le _ _).trans ?_
  by_cases z : k = 0
  · simp [z,frequency_zero]
  exact le_self_pow₀ (lattice_gap k z) (by norm_num)

private theorem signed_diss (N : ℝ) (u : ℝ → Spectrum) (t K : ℝ) :
    bandDiss N u (packWeight K) t ≤ bandDiss N u (signedRoot K) t := by
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
  rw [signed_root_sq,packWeight]
  split
  · rename_i h
    rw [Real.sq_sqrt h.1.le,signed_weight_low h.2]
  simpa using signed_weight_nonneg K k

theorem signed_balance {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t K H : ℝ}
    (rule : LogPackRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hk : 1 ≤ K)
    (kh : 4*K ≤ H) (hn : H ≤ (2:ℝ)^n)
    (low : ∀ x ∈ Icc s t, 5000*(1+viscRate (2^n) u x) ≤ K) :
    Real.log (1+viscRate (2^n) u t) ≤ Real.log (1+viscRate (2^n) u s) +
      500 * viscRate (2^n) u s + 500 * (∫ x in s..t, signedInput H K u x) := by
  let D := viscRate (2^n) u
  let w := signedRoot K
  let G := fun r => Real.log (1+D r) + 500 * bandStock (2^n) u w r
  let g := fun r => 2 * (residenceTransfer (2^n) u r - residenceViscosity (2^n) u r) /
    (1+D r) + 500 * (2 * (triFlow (2^n) u (fun k => w k ^ 2) r - bandDiss (2^n) u w r))
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have nz (r : ℝ) : 1+D r ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (visc_rate_nonneg _ _ _)).ne'
  have den : ContinuousOn (fun r => 1+D r) (Icc 0 T) :=
    continuousOn_const.add (visc_rate_cont cut)
  have cG : ContinuousOn G (Icc 0 T) := (den.log (fun r _ => nz r)).add
    (continuousOn_const.mul (band_stock_cont cut w))
  have cg : ContinuousOn g (Icc 0 T) :=
    ((continuousOn_const.mul (residence_cont cut)).div den (fun r _ => nz r)).add
      (continuousOn_const.mul (continuousOn_const.mul
        ((band_flow_cont cut w).sub (band_diss_cont cut w))))
  have deriv (r : ℝ) (mem : r ∈ Ioo s t) : HasDerivAt G (g r) r := by
    have h := Ioo_subset_Ioo hs ht mem
    exact (((residence_deriv cut h).const_add 1).log (nz r)).add
      ((band_stock_deriv cut h w).const_mul 500)
  have ig := (cg.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have cost := ((signed_input_cont cut H K).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have change := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st (cG.mono sub) deriv ig
  have cap := intervalIntegral.integral_mono_on st ig (cost.const_mul 500) (fun r mem => by
    have bound := pack_log_step rule cut data (sub mem) (zero_lt_one.trans_le hk) (low r mem)
    have input := signed_tail cut data (sub mem) hk kh hn (low r mem)
    have small : bandDiss H u w r ≤ bandDiss (2^n) u w r :=
      Finset.sum_le_sum_of_subset_of_nonneg (pack_grid_subset hn) (fun _ _ _ => by positivity)
    have pay : residenceViscosity (2^n) u r / (2*K) ≤ residenceViscosity (2^n) u r / K :=
      div_le_div_of_nonneg_left (rise_viscosity_nonneg _ _ _) (by positivity) (by linarith)
    unfold g D w signedInput
    unfold w at small
    linarith only [bound,input,small,pay,signed_diss (2^n) u r K])
  rw [change,intervalIntegral.integral_const_mul] at cap
  unfold G D w at cap
  linarith only [cap,(signed_stock (2^n) u t K).1,(signed_stock (2^n) u s K).2]

end PeriodicFlow
