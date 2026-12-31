/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.DampedSafety

/-!
# Multiplying a damped exponential by a finite-variation process

For a fixed terminal time, take uniform left sums converging almost surely
to the Itô integral of the product. Along a further subsequence the prefix
errors in the left sums for the damped exponential vanish uniformly. Summation
by parts controls the effect of weighting these errors by a random C¹ path.

This argument needs no independence between the path and the driver. Only the
product integrand needs a finite energy bound at the given horizon.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GimleLean.Probability

open Stepped

/-- Extending the derivative by its initial value to negative times gives a
C¹ function on the real line agreeing with the weight at nonnegative times. -/
private theorem weight_extension {a z : ℝ≥0 → ℝ} (ha : Continuous a)
    (hz : ∀ t : ℝ≥0, z t = 1 + ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), a u.toNNReal) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ t, deriv g t = a t.toNNReal) ∧
      (∀ t : ℝ≥0, g t = z t) ∧ g 0 = 1 := by
  let g := fun t : ℝ => 1 + ∫ u in (0 : ℝ)..t, a u.toNNReal
  have hc : Continuous (fun t : ℝ => a t.toNNReal) := ha.comp continuous_real_toNNReal
  have hd (t : ℝ) : HasDerivAt g (a t.toNNReal) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add 1
  refine ⟨g, contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩,
    fun t => (hd t).deriv, ?_, by simp [g]⟩
  · rw [show deriv g = _ from funext fun t => (hd t).deriv]
    exact hc
  · intro t
    rw [hz, ← intervalIntegral.integral_of_le t.coe_nonneg]

/-- Summation by parts bounds the weighted sum of the increments of a
residual process in terms of its maximum absolute value. -/
private theorem weighted_residual_bound {z e : ℕ → ℝ} {M δ : ℝ} {n : ℕ}
    (hz : ∀ k < n, |z (k + 1) - z k| ≤ M)
    (he : ∀ k ≤ n, |e k| ≤ δ) (he₀ : e 0 = 0) :
    |∑ k ∈ Finset.range n, z k * (e (k + 1) - e k)| ≤
      ((n : ℝ) * M + |z n|) * δ := by
  have hp (j : ℕ) (hj : j ≤ n) :
      |(∑ k ∈ Finset.range j, z k * (e (k + 1) - e k)) - z j * e j| ≤
        (j : ℝ) * M * δ := by
    induction j with
    | zero => simp [he₀]
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, add_mul, one_mul]
      rw [show ∀ x : ℝ, x + z j * (e (j + 1) - e j) - z (j + 1) * e (j + 1) =
        x - z j * e j - (z (j + 1) - z j) * e (j + 1) by intro x; ring]
      refine (abs_sub _ _).trans (add_le_add (ih (Nat.le_of_succ_le hj)) ?_)
      rw [abs_mul]
      exact mul_le_mul (hz j hj) (he _ hj) (abs_nonneg _) ((abs_nonneg _).trans (hz j hj))
  rw [add_mul]
  have h := add_le_add (hp n le_rfl) (mul_le_mul_of_nonneg_left (he n le_rfl) (abs_nonneg (z n)))
  rw [← abs_mul] at h
  have hb (x y : ℝ) : |x| ≤ |x - y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x - y) y
  exact (hb _ _).trans h

/-- Uniformly small prefix errors stay negligible after weighting by a C¹ path. -/
private theorem weighted_residual_limit {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (T : ℝ≥0)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {e : ℕ → ℕ → ℝ} (he : ∀ j k, k ≤ m j → |e j k| ≤ δ j) (he₀ : ∀ j, e j 0 = 0) :
    Tendsto (fun j => ∑ k ∈ Finset.range (m j),
      g ((k • (T / (m j : ℝ≥0)) : ℝ≥0) : ℝ) * (e j (k + 1) - e j k)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 (T : ℝ)) isCompact_Icc
  have hu := hδ.const_mul ((K : ℝ) * T + |g T|)
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with j hj
  let h := T / (m j : ℝ≥0)
  let t (k : ℕ) : ℝ := ((k • h : ℝ≥0) : ℝ)
  have ht : t (m j) = T := by
    unfold t h
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  have hs (k : ℕ) (hk : k ≤ m j) : t k ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    rw [← ht]
    exact NNReal.coe_le_coe.mpr (by rw [nsmul_eq_mul, nsmul_eq_mul]; gcongr)
  have hd (k : ℕ) (hk : k < m j) : |g (t (k + 1)) - g (t k)| ≤ K * (h : ℝ) := by
    have hh := hK.dist_le_mul _ (hs _ hk) _ (hs _ hk.le)
    have heq : t (k + 1) = t k + h := by simp [t, add_mul]
    rw [Real.dist_eq, Real.dist_eq, show t (k + 1) - t k = h by linarith,
      abs_of_nonneg h.coe_nonneg] at hh
    exact hh
  rw [Real.norm_eq_abs]
  refine (weighted_residual_bound (z := fun k => g (t k))
    hd (he j) (he₀ j)).trans_eq ?_
  rw [ht, mul_left_comm, show (m j : ℝ) * (h : ℝ) = T by
    unfold h; rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ (by positivity)]]

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- The exact coordinate minus the partial left sum with its initial value. -/
private noncomputable def prefixGap (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω)
    (k : ℕ) : ℝ :=
  let h := T / (n : ℝ≥0)
  let p := run (dampedPair h Prod.fst) (1, 1)
    (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k
  p.1 - p.2

/-- The maximum includes the initial mark, so it is defined even on the empty grid. -/
private noncomputable def maxGap (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
    (fun k => |prefixGap B T n ω k|)

/-- Every residual through the terminal mark lies within the maximum. -/
private theorem prefixGap_le {T : ℝ≥0} {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    |prefixGap B T n ω k| ≤ maxGap B T n ω :=
  Finset.le_sup' (fun i => |prefixGap B T n ω i|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Uniform control over the partial left sums, with no restriction on
the size of the terminal time. -/
private theorem maxGap_limit [MeasurableSpace Ω] {P : Measure Ω}
    (hB : IsBrownianReal B P) (T : ℝ≥0) :
    TendstoInMeasure P (maxGap B T) atTop (fun _ => 0) := by
  apply tendstoInMeasure_iff_norm.mpr
  intro δ hδ
  have hu := ENNReal.tendsto_ofReal
    (tendsto_const_div_atTop_nhds_zero_nat (dampedGridCost T / δ ^ 2))
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hb := damped_pair_breach T hδ measurable_fst (by simp) hn
  apply hb.measure_le (brownian_increment_law hB (T / n))
  refine ae_of_all _ fun ω h => ?_
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.range (n + 1)) (Finset.nonempty_range_iff.mpr (by omega))
    (fun k => |prefixGap B T n ω k|)
  refine ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), not_lt.mpr ?_⟩
  change δ ≤ ‖maxGap B T n ω - 0‖ at h
  rw [sub_zero, Real.norm_eq_abs, maxGap, he, abs_abs] at h
  exact h

/-- The weighted increments of the exact trajectory are ordinary left
Riemann–Stieltjes sums. Subtract the time drift before taking their limit. -/
private theorem exact_weighted_limit {w x a : ℝ≥0 → ℝ} {g : ℝ → ℝ}
    (hw : Continuous w) (hw₀ : w 0 = 1) (hg : ContDiff ℝ 1 g) (hg₀ : g 0 = 1)
    (hga : ∀ t, deriv g t = a t.toNNReal) (hx : ∀ t, x t = w t * g t)
    (T : ℝ≥0) :
    Tendsto (fun n : ℕ =>
      let h := T / (n : ℝ≥0)
      ∑ k ∈ Finset.range n, (g (k • h : ℝ≥0) * (w ((k + 1) • h) - w (k • h)) -
        -x (k • h) * (h : ℝ))) atTop
      (𝓝 (x T - 1 - ∫ u in Set.Ioc (0 : ℝ) T, -x u.toNNReal + w u.toNNReal * a u.toNNReal)) := by
  have hc : Continuous x := by
    rw [show x = _ from funext hx]
    exact hw.mul (hg.continuous.comp NNReal.continuous_coe)
  have hc' : Continuous (fun t : ℝ => -x t.toNNReal) := hc.neg.comp continuous_real_toNNReal
  have hw' : Continuous (fun t : ℝ => w t.toNNReal) := hw.comp continuous_real_toNNReal
  have hr := (tendsto_sum_mul_sub_uniform hg hw' T.coe_nonneg).sub
    (tendsto_sum_riemann_uniform hc' T.coe_nonneg)
  rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg,
    Real.toNNReal_coe, Real.toNNReal_zero, hg₀, hw₀, one_mul, mul_comm (g T), ← hx T] at hr
  simp only [← hga, mul_comm (w _) (deriv g _)]
  have hgw : Continuous (fun t : ℝ => deriv g t * w t.toNNReal) :=
    hg.continuous_deriv_one.mul hw'
  rw [integral_add hc'.integrableOn_Ioc hgw.integrableOn_Ioc, add_comm (∫ u in Set.Ioc (0 : ℝ) T,
      -x u.toNNReal), ← sub_sub]
  refine hr.congr fun n => ?_
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have ht (i : ℕ) : (T : ℝ) * i / n = ((i • (T / (n : ℝ≥0))) : ℝ≥0) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  have ht' : (T : ℝ) * (k + 1) / n = (((k + 1) • (T / (n : ℝ≥0))) : ℝ≥0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using ht (k + 1)
  simp only [ht', ht, Real.toNNReal_coe, NNReal.coe_div, NNReal.coe_natCast]

/-- The gap removes exactly the difference between increments of the
trajectory and increments of its left sums. -/
private theorem product_sum_eq {ω : Ω} (h₀ : B 0 ω = 0) {g : ℝ → ℝ} {x : ℝ≥0 → ℝ}
    (hx : ∀ t, x t = dampedPath B t ω * g t) (T : ℝ≥0) (n : ℕ) :
    let h := T / (n : ℝ≥0)
    (∑ k ∈ Finset.range n, (g (k • h : ℝ≥0) *
        (dampedPath B ((k + 1) • h) ω - dampedPath B (k • h) ω) - -x (k • h) * (h : ℝ))) -
      (∑ k ∈ Finset.range n, g (k • h : ℝ≥0) *
        (prefixGap B T n ω (k + 1) - prefixGap B T n ω k)) =
      ∑ k ∈ Finset.range n, x (k • h) * (B ((k + 1) • h) ω - B (k • h) ω) := by
  intro h
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let d := fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω
  let p := run (dampedPair h Prod.fst) (1, 1) d
  have he (j : ℕ) : prefixGap B T n ω j = dampedPath B (j • h) ω - (p j).2 := by
    exact congrArg (· - (p j).2) (damped_pair_exact h Prod.fst h₀ j)
  have hs : (p (k + 1)).2 = (p k).2 + -dampedPath B (k • h) ω * (h : ℝ) +
      dampedPath B (k • h) ω * d k := by
    unfold p d
    rw [run_succ]
    simp only [dampedPair, damped_pair_exact h _ h₀]
  rw [hx, he, he, hs]
  unfold d
  ring

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {X Z A : ℝ≥0 → Ω → ℝ}

/-- If Z starts at one with continuous time derivative A, then the product
X = G Z of the damped exponential G and Z has drift −X + G A and diffusion X.
The integral equation holds almost surely at each fixed terminal time. -/
theorem damped_product_ito (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (F s) P)
    (hX : Adapted F X) (hm : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2)
    (ha : ∀ᵐ ω ∂P, Continuous fun t => A t ω)
    (hz : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z t ω = 1 + ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), A u.toNNReal ω)
    (hx : ∀ᵐ ω ∂P, ∀ t, X t ω = dampedPath B t ω * Z t ω)
    (T : ℝ≥0)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞) :
    X T =ᵐ[P] fun ω => 1 + (∫ u in Set.Ioc (0 : ℝ) T,
      -X u.toNNReal ω + dampedPath B u.toNNReal ω * A u.toNNReal ω) + itoIntegral P F B X T ω := by
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [damped_continuous hB, ha, hz, hx] with ω hw ha' hz' hx'
    obtain ⟨g, hg, _, hgz, _⟩ := weight_extension ha' hz'
    simp_rw [hx', ← hgz]
    exact hw.mul (hg.continuous.comp NNReal.continuous_coe)
  obtain ⟨n, hn, hit⟩ := exists_tendsto_ito_sums hB.toIsPreBrownianReal hBF hInd hX hm hc T hE
  obtain ⟨i, hi, hmax⟩ := ((maxGap_limit hB T).comp hn).exists_seq_tendsto_ae
  let m := n ∘ i
  have ht : Tendsto m atTop atTop := hn.comp hi.tendsto_atTop
  filter_upwards [hB.eval_zero_ae_eq_zero, damped_continuous hB, ha, hz, hx, hit, hmax]
    with ω h₀ hw ha' hz' hx' hit' hmax'
  obtain ⟨g, hg, hga, hgz, hg₀⟩ := weight_extension ha' hz'
  have hw₀ : dampedPath B 0 ω = 1 := by simp [dampedPath, dampedFactor, geometricFactor, h₀]
  simp_rw [← hgz] at hx'
  have hr := (exact_weighted_limit (x := fun t => X t ω) (a := fun t => A t ω)
    hw hw₀ hg hg₀ hga hx' T).comp ht
  have he := weighted_residual_limit hg T ht (δ := fun j => maxGap B T (m j) ω) hmax'
    (e := fun j => prefixGap B T (m j) ω)
    (fun _ _ hk => prefixGap_le hk ω) (fun _ => sub_self (1 : ℝ))
  have hs := hr.sub he
  rw [sub_zero] at hs
  have hlim := tendsto_nhds_unique hs ((hit'.comp hi.tendsto_atTop).congr
    fun j => (product_sum_eq h₀ (x := fun t => X t ω) hx' T (m j)).symm)
  rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at hlim
  simpa only [add_assoc] using hlim

end GimleLean.Probability
