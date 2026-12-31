/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import MathlibExt.Probability.ItoFormula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Uniform left sums for continuous Itô integrands

For each fixed terminal time, finite energy of an adapted, jointly measurable
integrand with almost surely continuous paths yields almost sure convergence
along a deterministic sequence of uniform partitions. The unbounded integrand
itself need not have an integrable squared path supremum.

At each clipping level, bounded convergence gives a fine enough grid. The
clipping error tends to zero by the energy bound. Atlas then gives convergence
of the elementary integrals in L². Along an almost surely converging subsequence,
compactness makes clipping eventually inactive on each continuous path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GimleLean.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B H : ℝ≥0 → Ω → ℝ}

/-- Dominated convergence for the squared error of a pair of processes. -/
private theorem tendsto_integrandDist_of_dominated
    {X Y : ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hm : ∀ n, Measurable fun p : ℝ × Ω => X n p.1.toNNReal p.2 - Y n p.1.toNNReal p.2)
    (G : Ω × ℝ → ℝ≥0∞)
    (hG : (∫⁻ p, G p ∂P.prod (volume.restrict (Set.Ioc (0 : ℝ) t))) ≠ ∞)
    (hb : ∀ n ω, ∀ u ∈ Set.Ioc (0 : ℝ) t,
      ‖X n u.toNNReal ω - Y n u.toNNReal ω‖ₑ ^ 2 ≤ G (ω, u))
    (hc : ∀ᵐ ω ∂P, ∀ u ∈ Set.Ioc (0 : ℝ≥0) t,
      Tendsto (fun n => X n u ω - Y n u ω) atTop (𝓝 0)) :
    Tendsto (fun n => integrandDist P (X n) (Y n) t) atTop (𝓝 0) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) t)
  let D := fun n (p : Ω × ℝ) => ‖X n p.2.toNNReal p.1 - Y n p.2.toNNReal p.1‖ₑ ^ 2
  have hd (n : ℕ) : Measurable (D n) := ((hm n).comp measurable_swap).eNorm.pow_const 2
  have hu : ∀ᵐ p ∂P.prod μ, p.2 ∈ Set.Ioc (0 : ℝ) t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have he (n : ℕ) : integrandDist P (X n) (Y n) t = ∫⁻ p, D n p ∂P.prod μ :=
    (lintegral_prod _ (hd n).aemeasurable).symm
  simp_rw [he]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _p, 0 ∂P.prod μ by simp]
  refine tendsto_lintegral_of_dominated_convergence G hd
    (fun n => hu.mono fun p hp => hb n p.1 p.2 hp) hG ?_
  filter_upwards [hu, Measure.quasiMeasurePreserving_fst.ae hc] with p hp hc'
  have h := hc' p.2.toNNReal ⟨Real.toNNReal_pos.mpr hp.1, Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
  simpa [D] using ENNReal.Tendsto.pow (n := 2) h.eNorm

/-- Cut off large values continuously, preserving all coefficients in the interval. -/
private def clip (n : ℕ) (x : ℝ) : ℝ := min (max x (-(n : ℝ))) n

/-- Clipping preserves path continuity. -/
private theorem clip_cont (n : ℕ) : Continuous (clip n) :=
  (continuous_id.max continuous_const).min continuous_const

/-- The cutoff gives a deterministic bound for the elementary integrand. -/
private theorem clip_bound (n : ℕ) (x : ℝ) : |clip n x| ≤ (n : ℝ) :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (neg_le_self (Nat.cast_nonneg _)), min_le_right _ _⟩

/-- Clipping is inactive on the closed interval. -/
private theorem clip_eq (n : ℕ) {x : ℝ} (hx : |x| ≤ (n : ℝ)) : clip n x = x := by
  unfold clip
  rw [max_eq_left (abs_le.mp hx).1, min_eq_left (abs_le.mp hx).2]

/-- The original coefficient dominates the clipping error in absolute value. -/
private theorem clip_error (n : ℕ) (x : ℝ) : |x - clip n x| ≤ |x| := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  unfold clip
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_comm]
    exact le_min (le_max_of_le_left (sub_le_self _ (abs_nonneg _)))
      ((sub_nonpos.mpr (le_abs_self x)).trans hn)
  · rw [sub_le_iff_le_add]
    refine min_le_of_left_le (max_le ?_ ?_)
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact (neg_nonpos.mpr hn).trans (neg_le_iff_add_nonneg.mp (neg_le_abs x))

/-- The uniform elementary integrand obtained by clipping the left endpoint values. -/
private noncomputable def clipped_grid (hH : Adapted F H) (t : ℝ≥0) (n m : ℕ) :
    ElementaryIntegrand F :=
  ElementaryIntegrand.leftPoint F hH (clip_cont n).measurable (clip_bound n) t m

/-- In a nonempty grid the selected coefficient comes from a time at most
one mesh width away. The cells are open on the left and closed on the right. -/
private theorem clipped_grid_cell (hH : Adapted F H) {t u : ℝ≥0} (n : ℕ) {m : ℕ}
    (hm : m ≠ 0) (hu : u ∈ Set.Ioc 0 t) :
    ∃ v, dist v u ≤ (t : ℝ) / m ∧
      ∀ ω, (clipped_grid hH t n m).toProcess u ω = clip n (H v ω) := by
  let a := fun k : ℕ => t * k / m
  have hh := Ioc_subset_biUnion_Ioc m a (show u ∈ Set.Ioc (a 0) (a m) by simpa [a, hm] using hu)
  simp only [Set.mem_iUnion, Finset.mem_range] at hh
  obtain ⟨k, hk, hku⟩ := hh
  refine ⟨a k, ?_, fun ω => ElementaryIntegrand.toProcess_eq_of_mem
    (clipped_grid hH t n m) (i := ⟨k, hk⟩) hku ω⟩
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hku.1.le)), neg_sub,
    sub_le_iff_le_add]
  refine (NNReal.coe_le_coe.mpr hku.2).trans ?_
  unfold a
  push_cast
  exact le_of_eq (by ring)

/-- At fixed cutoff, the grid error tends to zero by path continuity and the
constant bound on both coefficients. -/
private theorem tendsto_clipped_grid [IsProbabilityMeasure P] (hH : Adapted F H)
    (hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2)
    (hc : ∀ᵐ ω ∂P, Continuous fun u => H u ω) (t : ℝ≥0) (n : ℕ) :
    Tendsto (fun m => integrandDist P (clipped_grid hH t n m).toProcess
      (fun u ω => clip n (H u ω)) t) atTop (𝓝 0) := by
  refine tendsto_integrandDist_of_dominated
    (fun m => (clipped_grid hH t n m).measurable_toProcess.sub ((clip_cont n).measurable.comp hm))
    (fun _ => ENNReal.ofReal ((n : ℝ) + n) ^ 2) ?_ ?_ ?_
  · rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ,
      Measure.restrict_apply_univ, Real.volume_Ioc]
    finiteness
  · intro m ω u hu
    have hg : |(clipped_grid hH t n m).toProcess u.toNNReal ω| ≤ (n : ℝ) := by
      by_cases hz : m = 0
      · subst m
        simp [clipped_grid, ElementaryIntegrand.toProcess, ElementaryIntegrand.leftPoint]
      obtain ⟨v, _, he⟩ := clipped_grid_cell hH (t := t) (u := u.toNNReal) n hz
        ⟨Real.toNNReal_pos.mpr hu.1, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
      rw [he ω]
      exact clip_bound n _
    rw [Real.eNorm_eq_ofReal_abs]
    exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal
      ((abs_sub _ _).trans (add_le_add hg (clip_bound n _)))) 2
  filter_upwards [hc] with ω hω
  intro u hu
  have hf := (clip_cont n).comp hω
  have hl : Tendsto (fun m => (clipped_grid hH t n m).toProcess u ω) atTop
      (𝓝 (clip n (H u ω))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := u)) ε hε
    filter_upwards [eventually_ne_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).eventually_lt_const hδ] with m hm0 hmδ
    obtain ⟨v, hv, he⟩ := clipped_grid_cell hH n hm0 hu
    rw [he ω]
    exact hd (hv.trans_lt hmδ)
  simpa only [sub_self] using hl.sub_const (clip n (H u ω))

/-- For each cutoff choose a sufficiently fine grid, also requiring at least
as many cells as the cutoff. The energy hypothesis controls the clipping error. -/
private theorem exists_clipped_grid [IsProbabilityMeasure P] (hH : Adapted F H)
    (hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2)
    (hc : ∀ᵐ ω ∂P, Continuous fun u => H u ω) (t : ℝ≥0)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun n => integrandDist P (clipped_grid hH t n (m n)).toProcess H t)
        atTop (𝓝 0) := by
  let C := fun n u ω => clip n (H u ω)
  have hCm (n : ℕ) : Measurable fun p : ℝ × Ω => C n p.1.toNNReal p.2 :=
    (clip_cont n).measurable.comp hm
  have ht : Tendsto (fun n => integrandDist P H (C n) t) atTop (𝓝 0) := by
    refine tendsto_integrandDist_of_dominated (fun n => hm.sub (hCm n))
      (fun p => ‖H p.2.toNNReal p.1‖ₑ ^ 2) ?_ ?_ ?_
    · rw [lintegral_prod (fun p : Ω × ℝ => ‖H p.2.toNNReal p.1‖ₑ ^ 2)
        ((hm.comp measurable_swap).eNorm.pow_const 2).aemeasurable]
      exact hE
    · intro n ω u _
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (clip_error n _)) 2
    · refine Eventually.of_forall fun ω u _ => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop |H u ω|)] with n hn
      unfold C
      rw [clip_eq n hn, sub_self]
  choose m hm' using fun n : ℕ => ((eventually_ge_atTop n).and
    ((tendsto_clipped_grid hH hm hc t n).eventually_lt_const
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)))).exists
  refine ⟨m, tendsto_atTop_mono (fun n => (hm' n).1) tendsto_id, ?_⟩
  have hbound := (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
    (a := 2) (Or.inr (by norm_num))).add
      (ENNReal.Tendsto.const_mul ht (a := 2) (Or.inr (by norm_num)))
  rw [mul_zero, add_zero] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => bot_le) fun n => ?_
  refine (integrandDist_le (clipped_grid hH t n (m n)).measurable_toProcess
    (Y := H) (Z := C n) hm (hCm n) t).trans ?_
  exact add_le_add (mul_le_mul_right (hm' n).2.le _) le_rfl

/-- If the path fits inside the cutoff, the elementary integral is exactly the
unclipped sum. The integrator and coefficient process can be different. -/
private theorem clipped_grid_sum (hH : Adapted F H) (B : ℝ≥0 → Ω → ℝ)
    {t : ℝ≥0} {n : ℕ} (m : ℕ) {ω : Ω} (hbound : ∀ u ≤ t, |H u ω| ≤ (n : ℝ)) :
    (clipped_grid hH t n m).itoIntegral B t ω =
      ∑ k ∈ Finset.range m, H (k • (t / (m : ℝ≥0))) ω *
        (B ((k + 1) • (t / (m : ℝ≥0))) ω - B (k • (t / (m : ℝ≥0))) ω) := by
  let a := fun k : ℕ => t * k / m
  refine (Fin.sum_univ_eq_sum_range (fun k => clip n (H (a k) ω) *
    (B (min (a (k + 1)) t) ω - B (min (a k) t) ω)) m).trans ?_
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m := Finset.mem_range.mp hk
  have h₀ : a k ≤ t := ElementaryIntegrand.mul_natCast_div_le_self hk'.le
  have h₁ : a (k + 1) ≤ t := ElementaryIntegrand.mul_natCast_div_le_self hk'
  have ha (j : ℕ) : a j = j • (t / (m : ℝ≥0)) := by
    rw [nsmul_eq_mul]
    unfold a
    ring
  rw [clip_eq n (hbound _ h₀), min_eq_left h₁, min_eq_left h₀, ha, ha]

/-- A continuous adapted integrand of finite energy belongs to the domain
of the Itô construction. Continuity need only hold almost surely. -/
theorem continuous_ito_approximable [IsProbabilityMeasure P] (hH : Adapted F H)
    (hHm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2)
    (hc : ∀ᵐ ω ∂P, Continuous fun u => H u ω) (t : ℝ≥0)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞) :
    IsItoApproximable P F H t := by
  have hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2 :=
    hHm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨m, _, hmesh⟩ := exists_clipped_grid hH hm hc t hE
  exact ⟨measurable_restrictIoc hm t, fun n => clipped_grid hH t n (m n), hmesh⟩

/-- For each fixed time, uniform left-point sums for a continuous finite-energy
integrand converge almost surely along a deterministic sequence of grid sizes. -/
theorem exists_tendsto_ito_sums (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    (hH : Adapted F H) (hHm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2)
    (hc : ∀ᵐ ω ∂P, Continuous fun u => H u ω) (t : ℝ≥0)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => ∑ k ∈ Finset.range (m n), H (k • (t / (m n : ℝ≥0))) ω *
        (B ((k + 1) • (t / (m n : ℝ≥0))) ω - B (k • (t / (m n : ℝ≥0))) ω))
        atTop (𝓝 (itoIntegral P F B H t ω)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2 :=
    hHm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨m, hm_top, hmesh⟩ := exists_clipped_grid hH hm hc t hE
  let K := fun n => clipped_grid hH t n (m n)
  have hL := tendsto_toL2_itoIntegral (H := H) (Kn := K) hB hBF hInd
    (measurable_restrictIoc (H := H) hm t) hmesh
  have hIto : TendstoInMeasure P (fun n => (K n).itoIntegral B t) atTop
      (itoIntegral P F B H t) := by
    refine (tendstoInMeasure_of_tendsto_Lp hL).congr ?_ (itoIntegral_ae_eq P F B H t).symm
    intro n
    have hmem := (K n).memLp_itoIntegral hB t
    rw [toL2, dite_eq_left hmem]
    exact hmem.coeFn_toLp
  obtain ⟨i, hi, hI⟩ := hIto.exists_seq_tendsto_ae
  refine ⟨m ∘ i, hm_top.comp hi.tendsto_atTop, ?_⟩
  filter_upwards [hI, hc] with ω hiω hω
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    hω.continuousOn
  have hiℝ : Tendsto (fun k => (i k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hi.tendsto_atTop
  refine hiω.congr' ?_
  filter_upwards [hiℝ.eventually (eventually_ge_atTop M)] with k hnk
  refine clipped_grid_sum hH B (n := i k) (m (i k)) ?_
  intro u hu
  rw [← Real.norm_eq_abs]
  exact (hM u ⟨zero_le, hu⟩).trans hnk

end GimleLean.Probability
