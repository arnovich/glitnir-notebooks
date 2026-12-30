import PeriodicFlow.LogObstruction
import PeriodicFlow.LogRecover
import PeriodicFlow.LogReverse

/-! Regularity is equivalent to a finite certificate at some integer
cutoff. In particular, intermediate positive lower limits below four
are impossible for an actual sequence of Galerkin budgets. -/
namespace PeriodicFlow
open Filter Set
open scoped Topology

variable {Z : Spectrum} {T R : ℝ}

theorem LogRegular.bounded (reg : LogRegular Z T) (data : PhysicalData Z) (ht : 0 < T) :
    ∃ K : ℝ, ∀ N : ℝ, K < N → 0 ≤ galBudgetAt Z N T ∧ galBudgetAt Z N T ≤ K := by
  obtain ⟨u,seg,init⟩ := log_recover data ht reg
  obtain ⟨K,bound⟩ := log_reverse data ht
    (seg.evolution ref_direction_unit frequency_nonneg ref_length_add) init
  refine ⟨max 0 K,fun N high => ?_⟩
  have hn := (le_max_left _ _).trans_lt high
  obtain ⟨z,g,cut⟩ := log_exists data hn ht.le
  rw [gal_budget_eq data hn ht.le cut]
  exact ⟨intervalIntegral.integral_nonneg ht.le (fun s _ => sq_nonneg (logSize z s)),
    (bound N ((le_max_right _ _).trans_lt high) z g cut).trans (le_max_right _ _)⟩

theorem LogRegular.ratio (reg : LogRegular Z T) (data : PhysicalData Z) (ht : 0 < T) :
    logRatio Z T = 0 := by
  obtain ⟨K,bound⟩ := reg.bounded data ht
  have large := tendsto_natCast_atTop_atTop (R := ℝ)
  have lim : Tendsto (fun n : ℕ => galBudgetAt Z n T / Real.log (n:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((Real.tendsto_log_atTop.comp large).const_div_atTop K) ?_ ?_
    · filter_upwards [large.eventually_gt_atTop K, large.eventually_gt_atTop 1] with n hn h1
      exact div_nonneg (bound n hn).1 (Real.log_pos h1).le
    · filter_upwards [large.eventually_gt_atTop K, large.eventually_gt_atTop 1] with n hn h1
      exact div_le_div_of_nonneg_right (bound n hn).2 (Real.log_pos h1).le
  simpa only [logRatio,EReal.coe_zero] using (EReal.tendsto_coe.mpr lim).liminf_eq

theorem log_dichotomy (data : PhysicalData Z) (ht : 0 < T) :
    logRatio Z T = 0 ∨ 4 ≤ logRatio Z T := by
  by_cases reg : LogRegular Z T
  · exact Or.inl (reg.ratio data ht)
  · exact Or.inr (log_liminf_obstruction data ht reg)

theorem log_characterization (data : PhysicalData Z) (ht : 0 < T) :
    LogRegular Z T ↔ logRatio Z T < 4 := by
  refine ⟨fun reg => ?_,fun h => Classical.byContradiction fun fail =>
    (not_le.mpr h) (log_liminf_obstruction data ht fail)⟩
  rw [reg.ratio data ht]
  norm_num

theorem log_finite_certificate (data : PhysicalData Z) (ht : 0 < T) (pos : 0 < R)
    (cap : mass Z ≤ R) :
    LogRegular Z T ↔ ∃ n : ℕ, R < (n:ℝ) ∧ galBudgetAt Z n T < logThreshold n R := by
  refine ⟨fun reg => log_cut_from_growth pos ((log_characterization data ht).mp reg),?_⟩
  rintro ⟨n,high,pass⟩
  exact log_continue data ht pos cap high pass

theorem log_unit_iff : (∀ Z, PhysicalData Z → NoBlowup (field Z)) ↔
    ∀ Z, PhysicalData Z → logRatio Z 1 < 4 := by
  refine ⟨fun global Z data => ?_, log_global⟩
  obtain ⟨v,p,h⟩ := global Z data
  apply (log_characterization data zero_lt_one).mp
  refine ⟨2,by norm_num,v,p,h.trace,fun t ht => h.realVelocity t ht.1,
    fun t ht => h.realPressure t ht.1,fun t ht => h.zeroMean t ht.1,
    fun t ht => h.gauge t ht.1,h.smoothVelocity 2 (by norm_num),
    h.smoothPressure 2 (by norm_num),fun t ht => h.solves t ht.1,
    fun t ht x => (h.momentum t ht.1 x).mono Icc_subset_Ici_self,fun t _ => h.unique t⟩

end PeriodicFlow
