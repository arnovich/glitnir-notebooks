import PeriodicFlow.LogEnergy
import PeriodicFlow.LogSymmetry

/-! Exact kinetic energy law on an interval of a spherical Galerkin solution.
No regularity of an infinite-dimensional evolution enters this estimate. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory
open scoped InnerProductSpace

def logKinetic (N : ℝ) (Z : Spectrum) := ∑ k ∈ (log_finite N).toFinset, ‖Z k‖ ^ 2

variable {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

private theorem kinetic_start (cut : LogCut N T Z z g) (data : PhysicalData Z) :
    logKinetic N (velocity frequency (z 0)) = logKinetic N Z := by
  apply Finset.sum_congr rfl
  intro k hk
  have keep : frequency k ≤ N := (log_finite N).mem_toFinset.mp hk
  rw [velocity, cut.init, ite_eq_left keep,inverseWeight]
  by_cases zero : k = 0
  · simp [zero,data.mean]
  rw [frequency, smul_inv_smul₀ (mt (ref_length_zero k).mp zero)]

private theorem kinetic_deriv (cut : LogCut N T Z z g) (data : PhysicalData Z)
    (hn : 0 < N) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun t => logKinetic N (velocity frequency (z t)))
      (-2 * ∑ k ∈ (log_finite N).toFinset,
        frequency k ^ 2 * ‖velocity frequency (z s) k‖ ^ 2) s := by
  let S := (log_finite N).toFinset
  let v := fun t => velocity frequency (z t)
  have mem := Ioo_subset_Icc_self hs
  have off (k : RefGrid) (hk : k ∉ S) : v s k = 0 := by
    have outside := lt_of_not_ge (fun h : frequency k ≤ N => hk ((log_finite N).mem_toFinset.mpr h))
    simp [v,velocity,cut.support s mem k outside]
  let rate := fun k => (⟪v s k,velocity frequency (flux refDirection (v s)) k⟫_ℂ).re
  have eq : ∑ k ∈ S, rate k = 0 := log_energy_cancel (cut.physical data hn s mem) S off
  have step (k : RefGrid) (hk : k ∈ S) :
      HasDerivAt (fun t => ‖v t k‖ ^ 2)
        (2 * (rate k - frequency k ^ 2 * ‖v s k‖ ^ 2)) s := by
    have keep : frequency k ≤ N := (log_finite N).mem_toFinset.mp hk
    have d := (cut.path.eqn k s hs).const_smul (frequency k)
    rw [cut.source s mem k, ite_eq_left keep,smul_sub,smul_comm (frequency k)] at d
    have cv : HasDerivAt (fun t => v t k)
        (velocity frequency (flux refDirection (v s)) k - frequency k ^ 2 • v s k) s := d
    convert cv.norm_sq using 1
    rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
    rfl
  have total := HasDerivAt.fun_sum (u := S) (A := fun k t => ‖v t k‖ ^ 2) step
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,eq,zero_sub,mul_neg,← neg_mul] at total
  exact total

theorem LogCut.energy_eq (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    logKinetic N (velocity frequency (z t)) +
      2 * (∫ s in (0:ℝ)..t, ∑ k ∈ (log_finite N).toFinset,
        frequency k ^ 2 * ‖velocity frequency (z s) k‖ ^ 2) = logKinetic N Z := by
  let E := fun s => logKinetic N (velocity frequency (z s))
  let D := fun s => ∑ k ∈ (log_finite N).toFinset,
    frequency k ^ 2 * ‖velocity frequency (z s) k‖ ^ 2
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have ce : ContinuousOn E (Icc 0 t) := continuousOn_finsetSum _ fun k _ =>
    ((cut.path.vel.cont k).mono sub).norm.pow 2
  have cd : ContinuousOn D (Icc 0 t) := continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul (((cut.path.vel.cont k).mono sub).norm.pow 2)
  have d (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) : HasDerivAt E (-2 * D s) s :=
    kinetic_deriv cut data hn s (Ioo_subset_Ioo le_rfl ht.2 hs)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ce d
    ((cd.intervalIntegrable_of_Icc ht.1).const_mul (-2))
  rw [intervalIntegral.integral_const_mul,show E 0 = logKinetic N Z from kinetic_start cut data]
    at eq
  change E t + 2 * (∫ s in (0:ℝ)..t, D s) = logKinetic N Z
  linarith only [eq]

theorem LogCut.decay (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    logKinetic N (velocity frequency (z t)) ≤ logKinetic N Z := by
  rw [← cut.energy_eq data hn t ht]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg ht.1 fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

end PeriodicFlow
