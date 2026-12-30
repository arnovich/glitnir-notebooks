import PeriodicFlow.SimilarityBridge
import PeriodicFlow.SimilarityBudget

/-! A fixed finite triad observable converges up to the terminal time.
The physical velocity is required to solve the equation on smooth prefixes
only. Its assigned value at the terminal time is immaterial. -/
namespace PeriodicFlow
open Filter Set MeasureTheory
open scoped Topology

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {v : ℝ → Wind} {H T s t : ℝ}
    (cuts : ∀ n : ℕ, LogCut (2^n) T Z (u n) (f n)) (data : PhysicalData Z)
include cuts data

theorem similarity_modes (slab : ∀ R : ℝ, 0 < R → R < T →
    ∃ S > R, ∃ p, LogSlab (field Z) S v p) (ht : t ∈ Ioo (0:ℝ) T) (k : RefGrid) :
    Tendsto (fun n => velocity frequency (u n t) k) atTop
      (𝓝 (velocity frequency (inverseWeight (coefficient (v t))) k)) := by
  obtain ⟨S,lt,p,hs⟩ := slab _ ht.1 ht.2
  obtain ⟨z,seg,start,eq⟩ := hs.recover data ht.1 lt
  have hz := seg.evolution ref_direction_unit frequency_nonneg ref_length_add
  obtain ⟨K,bound⟩ := log_reverse data ht.1 hz start
  let Y := max 0 K
  have endpt := right_mem_Icc.mpr ht.1.le
  have big := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have conv : Tendsto (fun n => u n t k) atTop (𝓝 (z t k)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (big.const_div_atTop (mass Z * Real.exp Y))
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [big.eventually_gt_atTop K,big.eventually_gt_atTop (mass Z * Real.exp Y)]
      with n large more
    have cut := (cuts n).shorten ht.2.le
    have budget : logBudget (u n) t ≤ Y := (bound _ large _ _ cut).trans (le_max_right _ _)
    have err := similarity_error hz start cut data (by positivity) (le_max_left _ _) budget
      more t endpt
    rw [dist_comm,dist_eq_norm]
    exact ((hz.reg.sub cut.path.reg).series t endpt |>.le_tsum k
      (fun _ _ => norm_nonneg _)).trans err
  have same : velocity frequency (inverseWeight (coefficient (v t))) k =
      frequency k • z t k := by
    rw [← eq t endpt]
    by_cases zero : frequency k = 0
    · simp [velocity,inverseWeight,zero]
    simp [velocity,inverseWeight,smul_smul,zero]
  rw [same]
  exact tendsto_const_nhds.smul conv

/-- Finite sums over the fixed observation radius commute with the
Galerkin limit at any positive time strictly before the endpoint. -/
theorem similarity_point (slabs : ∀ R : ℝ, 0 < R → R < T →
    ∃ S > R, ∃ p, LogSlab (field Z) S v p) (H : ℝ) (ht : t ∈ Ioo (0:ℝ) T) :
    Tendsto (fun n => triadPrefix H (u n) H t) atTop
      (𝓝 (triadPrefix H (fun x => inverseWeight (coefficient (v x))) H t)) := by
  have mode := similarity_modes cuts data slabs ht
  have input (k : RefGrid) :
      Tendsto (fun n => triadInput H (velocity frequency (u n t)) k) atTop
        (𝓝 (triadInput H (velocity frequency (inverseWeight (coefficient (v t)))) k)) := by
    unfold triadInput
    exact tendsto_finsetSum _ fun q _ =>
      (tendsto_const_nhds.mul (mode (k-q)).norm).mul (mode q).norm
  unfold triadPrefix
  refine tendsto_finsetSum _ fun k _ => ?_
  by_cases onBand : 0 < frequency k ∧ frequency k ≤ H
  · simp only [ite_eq_left onBand]
    exact ((input k).pow 2).div_const _
  simp only [ite_eq_right onBand]
  exact tendsto_const_nhds

private theorem similarity_dominated (slabs : ∀ R : ℝ, 0 < R → R < T →
    ∃ S > R, ∃ p, LogSlab (field Z) S v p) (hh : 1 ≤ H) (hs : s ∈ Icc (0:ℝ) T) :
    IntervalIntegrable (triadPrefix H (fun x => inverseWeight (coefficient (v x))) H)
      volume s T ∧
    Tendsto (fun n => ∫ t in s..T, triadPrefix H (u n) H t) atTop
      (𝓝 (∫ t in s..T, triadPrefix H (fun x => inverseWeight (coefficient (v x))) H t)) := by
  let F := fun n => triadPrefix H (u n) H
  let a := triadPrefix H (fun x => inverseWeight (coefficient (v x))) H
  let B := 125*H^4*mass Z^4
  let μ : Measure ℝ := volume.restrict (Ioo s T)
  have sub : Ioo s T ⊆ Ioo (0:ℝ) T := Ioo_subset_Ioo hs.1 le_rfl
  have meas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((triad_prefix_cont_at (cuts n) H H).mono
      (sub.trans Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  have conv : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (a t)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => similarity_point cuts data slabs H (sub ht)
  have bound : Integrable (fun _ => B) μ := by
    change IntegrableOn (fun _ => B) (Ioo s T) volume
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have high := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (2*H)
  have cap (n : ℕ) (large : 2*H ≤ (2:ℝ)^n) (t : ℝ) (ht : t ∈ Ioo s T) :
      ‖F n t‖ ≤ B := by
    rw [Real.norm_of_nonneg (show 0 ≤ F n t from triad_prefix_nonneg _ _ _ _)]
    exact similarity_cap (cuts n) data (Ioo_subset_Icc_self (sub ht)) hh large
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2).mpr
    refine bound.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas conv) ?_
    filter_upwards [conv,ae_restrict_mem measurableSet_Ioo] with t lim ht
    exact le_of_tendsto lim.norm (high.mono fun n large => cap n large t ht)
  simp only [intervalIntegral.integral_of_le hs.2,integral_Ioc_eq_integral_Ioo]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall meas)
    (high.mono fun n large => (ae_restrict_mem measurableSet_Ioo).mono (cap n large))
    bound conv

/-- The physical triad observable has a finite integral even on intervals
that reach the proposed first singular time. -/
theorem similarity_integrable (_ht : 0 < T) (slabs : ∀ R : ℝ, 0 < R → R < T →
    ∃ S > R, ∃ p, LogSlab (field Z) S v p) (hh : 1 ≤ H) (hs : s ∈ Icc (0:ℝ) T) :
    IntervalIntegrable (triadPrefix H (fun x => inverseWeight (coefficient (v x))) H)
      volume s T :=
  (similarity_dominated cuts data slabs hh hs).1

/-- Take the cutoff limit at fixed observation radius on any terminal
interval, including the full time interval. -/
theorem similarity_limit (_ht : 0 < T) (slabs : ∀ R : ℝ, 0 < R → R < T →
    ∃ S > R, ∃ p, LogSlab (field Z) S v p) (hh : 1 ≤ H) (hs : s ∈ Icc (0:ℝ) T) :
    Tendsto (fun n => ∫ t in s..T, triadPrefix H (u n) H t) atTop
      (𝓝 (∫ t in s..T, triadPrefix H (fun x => inverseWeight (coefficient (v x))) H t)) :=
  (similarity_dominated cuts data slabs hh hs).2

end PeriodicFlow
