import PeriodicFlow.LogPackStep
import PeriodicFlow.LogPackTail

/-! The growth of log(1 + enstrophy) and the critical energy of the
low modes can be charged to the same finite observation. -/
namespace PeriodicFlow
open Set MeasureTheory

theorem pack_balance {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t K H : ℝ}
    (rule : LogPackRule) (absorb : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hk : 1 ≤ K)
    (kh : 2*K ≤ H) (hn : H ≤ (2:ℝ)^n)
    (low : ∀ x ∈ Icc s t, 5000*(1+viscRate (2^n) u x) ≤ K) :
    Real.log (1+viscRate (2^n) u t) ≤ Real.log (1+viscRate (2^n) u s) +
      500 * viscRate (2^n) u s + 500 * (∫ x in s..t, triadPrefix H u H x) := by
  let D := viscRate (2^n) u
  let w := packWeight K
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
  have cost := ((triad_prefix_cont_at cut H H).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have change := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st (cG.mono sub) deriv ig
  have cap := intervalIntegral.integral_mono_on st ig (cost.const_mul 500) (fun r mem => by
    have bound := pack_log_step rule cut data (sub mem) (zero_lt_one.trans_le hk) (low r mem)
    have input := pack_observed_input absorb cut data (sub mem) hk kh hn (low r mem)
    unfold g D w
    linarith only [bound,input])
  rw [change,intervalIntegral.integral_const_mul] at cap
  unfold G D w at cap
  linarith only [cap,(pack_stock_bound (2^n) u t K).1,(pack_stock_bound (2^n) u s K).2]

end PeriodicFlow
