import PeriodicFlow.BandAbsolute

/-! A bound on the initial mismatch and accumulated forcing, uniform
in the larger radius. Both terms share the retained velocity estimate. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N K T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

private theorem band_tail (nested : N ≤ K) {X : Spectrum}
    (series : Summable fun k => ‖X k‖) :
    mass (logProject K X - logProject N X) ≤ mass (X - logProject N X) := by
  have tail : Summable fun k => ‖(X - logProject N X) k‖ := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) series
    by_cases keep : frequency k ≤ N <;> simp [logProject,keep]
  have cmp (k : RefGrid) : ‖(logProject K X - logProject N X) k‖ ≤ ‖(X - logProject N X) k‖ := by
    by_cases keep : frequency k ≤ K
    · simp [logProject,keep]
    simp [logProject,keep,show ¬ frequency k ≤ N from fun h => keep (h.trans nested)]
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) cmp tail).tsum_le_tsum cmp tail

/-- Both the initial mismatch and the integrated band flux are bounded
by the corresponding full tails of the reference path. -/
theorem band_seed_le (low : LogCut N T Z z g) (data : PhysicalData Z)
    (nested : N ≤ K) (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) :
    bandSeed N K t Z z ≤ mass (inverseWeight Z - z 0) +
      (∫ s in (0:ℝ)..t, mass (residualDefect (z s) (g s))) := by
  have inv : PhysicalData (inverseWeight Z) := inverse_data (x := mass (inverseWeight Z))
    ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
  have start := band_tail nested (X := inverseWeight Z) (by simpa using inv.rapid 0)
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) mem.2
  have force : (∫ s in (0:ℝ)..t, bandDefect N K z s) ≤
      ∫ s in (0:ℝ)..t, mass (residualDefect (z s) (g s)) := by
    refine intervalIntegral.integral_mono_on mem.1
      (((band_defect_cont low K).mono sub).intervalIntegrable_of_Icc mem.1)
      ((low.path.residual.total.mono sub).intervalIntegrable_of_Icc mem.1) ?_
    intro s hs
    rw [residualDefect,show g s = logProject N (flux refDirection (velocity frequency (z s)))
      from funext (low.source s (sub hs))]
    exact band_tail nested ((low.path.vel.accel refDirection ref_direction_unit).series s (sub hs))
  rw [show z 0 = logProject N (inverseWeight Z) from funext low.init]
  exact add_le_add start force

private theorem seed_balance (low : LogCut N T Z z g) (data : PhysicalData Z)
    (hn : 0 < N) (nested : N ≤ K) (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) :
    bandSeed N K t Z z + logSize z t / N ≤
      mass Z / N + ∫ s in (0:ℝ)..t, logSize z s ^ 2 * (logSize z s / N) / 4 := by
  have seed := band_seed_le low data nested t mem
  have init := low.initial data hn
  have bal := low.balance hn t mem
  unfold logSize
  linarith only [seed,init,bal]

/-- At fixed reference budget the seed decays inversely with the
reference cutoff, irrespective of how many new modes are admitted. -/
theorem band_seed_bound (low : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (nested : N ≤ K) (ht : 0 ≤ T) :
    bandSeed N K T Z z ≤ mass Z / N * Real.exp (logBudget z T / 4) := by
  let Q := fun s => bandSeed N K s Z z + logSize z s / N
  let k := fun s => logSize z s ^ 2 / 4
  have size : ContinuousOn (logSize z) (Icc 0 T) := low.path.vel.total
  have cq : ContinuousOn Q (Icc 0 T) := by
    have prim := intervalIntegral.continuousOn_primitive_interval'
      ((band_defect_cont low K).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rw [uIcc_of_le ht] at prim
    exact (continuousOn_const.add prim).add (size.div_const N)
  have ck : ContinuousOn k (Icc 0 T) := (size.pow 2).div_const 4
  have kn (s : ℝ) (_ : s ∈ Icc (0:ℝ) T) : 0 ≤ k s := div_nonneg (sq_nonneg _) (by norm_num)
  have step (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) :
      Q t ≤ mass Z / N + ∫ s in (0:ℝ)..t, k s * Q s := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) mem.2
    have prod := (((size.pow 2).mul (size.div_const N)).div_const 4).mono sub
    refine (seed_balance low data hn nested t mem).trans (add_le_add_right
      (intervalIntegral.integral_mono_on mem.1 (prod.intervalIntegrable_of_Icc mem.1)
        (((ck.mul cq).mono sub).intervalIntegrable_of_Icc mem.1) ?_) _)
    intro s hs
    change logSize z s ^ 2 * (logSize z s / N) / 4 ≤ k s * Q s
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (band_seed_nonneg N K Z z hs.1))
      (kn s (sub hs))
  have cap := integral_comparison (div_nonneg (mass_nonneg Z) hn.le) ht cq ck kn step
  unfold k at cap
  rw [intervalIntegral.integral_div] at cap
  exact (le_add_of_nonneg_right (div_nonneg (mass_nonneg _) hn.le)).trans cap

end PeriodicFlow
