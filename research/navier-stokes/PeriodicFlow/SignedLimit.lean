import PeriodicFlow.SignedCost
import PeriodicFlow.LogPackTail
import PeriodicFlow.SimilarityLimit

/-! L¹ convergence at fixed observation radius controls signed integrals
uniformly in their stopping times, even when those times approach T. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

def signedPhysical (v : ℝ → Wind) (H : ℝ) :=
  signedInput H (H/4) (fun x => inverseWeight (coefficient (v x)))

theorem signed_cap {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t H : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (absorb : TriadAbsorbRule)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 1 ≤ H) (hn : 2*H ≤ (2:ℝ)^n) :
    ‖signedInput H (H/4) u t‖ ≤ 125*H^4*mass Z^4 + 2*H^3*mass Z^2 := by
  let v := velocity frequency (u t)
  have energy : logKinetic (2^n) v ≤ mass Z^2 :=
    (cut.decay data (by positivity) t ht).trans (visc_squares _ (by simpa using data.rapid 0))
  have sub := pack_grid_subset (show H ≤ (2:ℝ)^n by linarith only [hh,hn])
  have small : bandDiss H u (signedRoot (H/4)) t ≤ H^3 * mass Z^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left energy (by positivity))
    rw [logKinetic,Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
      (f := fun k => H^3 * ‖v k‖^2) (fun _ _ _ => by positivity))
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have low : frequency k ≤ H := (log_finite H).mem_toFinset.mp hk
    rw [signed_root_sq,pow_succ H 2]
    exact mul_le_mul (pow_le_pow_left₀ (frequency_nonneg _) low 2)
      ((signed_weight_le _ _).trans low) (signed_weight_nonneg _ _) (sq_nonneg _)
  have nn : 0 ≤ bandDiss H u (signedRoot (H/4)) t := Finset.sum_nonneg fun _ _ => by positivity
  rw [signedInput,Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg nn]
  linarith only [small,signed_exchange_bound cut data absorb ht H (H/4),
    similarity_cap cut data ht hh hn]

variable {Z : Spectrum} {T H : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data
variable {v : ℝ → Wind}
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include slabs

theorem signed_point (H : ℝ) {t : ℝ} (mem : t ∈ Ioo (0:ℝ) T) :
    Tendsto (fun n => signedInput H (H/4) (u n) t) atTop (𝓝 (signedPhysical v H t)) := by
  have mode := similarity_modes cuts data slabs mem
  let a := fun n => velocity frequency (u n t)
  let b := velocity frequency (inverseWeight (coefficient (v t)))
  have pair (k q : RefGrid) : Tendsto (fun n => triExchange (a n) k q) atTop
      (𝓝 (triExchange b k q)) := by
    have work : Tendsto (fun n => Complex.I * ⟪refVector k, a n (k-q)⟫_ℂ *
        ⟪a n k, a n q⟫_ℂ) atTop (𝓝 (Complex.I * ⟪refVector k, b (k-q)⟫_ℂ * ⟪b k, b q⟫_ℂ)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.inner (mode (k-q)))).mul
        ((mode k).inner (mode q))
    exact ((Complex.continuous_re.tendsto _).comp work).neg
  unfold signedPhysical signedInput signedExchange bandDiss
  exact (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun q _ =>
    tendsto_const_nhds.mul (pair k q)).sub
      (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ((mode k).norm.pow 2))

include ht

theorem signed_l1 (absorb : TriadAbsorbRule) (hh : 1 ≤ H) :
    IntervalIntegrable (signedPhysical v H) volume (0:ℝ) T ∧
    Tendsto (fun n => ∫ t in (0:ℝ)..T,
      ‖signedInput H (H/4) (u n) t - signedPhysical v H t‖) atTop (𝓝 0) := by
  let F := fun n => signedInput H (H/4) (u n)
  let a := signedPhysical v H
  let B := 125*H^4*mass Z^4 + 2*H^3*mass Z^2
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) T)
  have meas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((signed_input_cont (cuts n) H (H/4)).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have conv : ∀ᵐ t ∂μ, Tendsto (fun n => F n t) atTop (𝓝 (a t)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ m => signed_point cuts data slabs H m
  have ma := aestronglyMeasurable_of_tendsto_ae atTop meas conv
  have bound : Integrable (fun _ => B) μ := by
    change IntegrableOn (fun _ => B) (Ioo (0:ℝ) T) volume
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have high := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (2*H)
  have cap (n : ℕ) (large : 2*H ≤ (2:ℝ)^n) (t : ℝ) (m : t ∈ Ioo (0:ℝ) T) :
      ‖F n t‖ ≤ B := signed_cap (cuts n) data absorb (Ioo_subset_Icc_self m) hh large
  have dom : ∀ᵐ t ∂μ, ‖a t‖ ≤ B := by
    filter_upwards [conv,ae_restrict_mem measurableSet_Ioo] with t lim m
    exact le_of_tendsto lim.norm (high.mono fun n large => cap n large t m)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr (bound.mono' ma dom),?_⟩
  simp only [intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]
  have close : Tendsto (fun n => ∫ t, ‖F n t - a t‖ ∂μ) atTop (𝓝 (∫ _t, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B+B)
      (Eventually.of_forall fun n => ((meas n).sub ma).norm) ?_ (bound.add bound) ?_
    · filter_upwards [high] with n large
      filter_upwards [dom,ae_restrict_mem measurableSet_Ioo] with t ok m
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (cap n large t m) ok)
    filter_upwards [conv] with t ht'
    simpa using (ht'.sub (tendsto_const_nhds (x := a t))).norm
  rw [integral_zero] at close
  exact close

end PeriodicFlow
