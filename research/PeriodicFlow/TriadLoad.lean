import PeriodicFlow.OctaveBalance
import PeriodicFlow.TriConvolution
import PeriodicFlow.TriadAbsorption
import PeriodicFlow.TriadProjection

/-! A nonnegative majorant depending only on the frequency geometry
and the magnitudes of the two inputs to each retained output. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped InnerProductSpace

def triadInput (N : ℝ) (v : Spectrum) (k : RefGrid) :=
  ∑ q ∈ (log_finite N).toFinset, triadAltitude k q * ‖v (k-q)‖ * ‖v q‖

def triadLoad (N : ℝ) (u : ℝ → Spectrum) (R t : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    if R < frequency k ∧ frequency k ≤ 2*R then
      triadInput N (velocity frequency (u t)) k ^ 2 / frequency k else 0

theorem triad_input_nonneg (N : ℝ) (v : Spectrum) (k : RefGrid) :
    0 ≤ triadInput N v k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (triad_altitude_nonneg _ _) (norm_nonneg _)) (norm_nonneg _)

theorem triad_load_nonneg (N : ℝ) (u : ℝ → Spectrum) (R t : ℝ) :
    0 ≤ triadLoad N u R t := by
  refine Finset.sum_nonneg fun k _ => ?_
  split
  · exact div_nonneg (sq_nonneg _) (frequency_nonneg _)
  · exact le_rfl

theorem triad_input_row {v : Spectrum} (data : PhysicalData v) {N : ℝ}
    (off : ∀ k ∉ (log_finite N).toFinset, v k = 0) (k : RefGrid) :
    inner ℝ (v k) (velocity frequency (flux refDirection v) k) ≤ ‖v k‖ * triadInput N v k := by
  rw [tri_row data _ off,triadInput,Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => (le_abs_self _).trans ((triad_projection data k q).trans ?_)
  exact le_of_eq (by ring)

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t R : ℝ}

private theorem off_grid (cut : LogCut (2^n) T Z u f) (ht : t ∈ Icc (0:ℝ) T)
    (k : RefGrid) (hk : k ∉ (log_finite (2^n)).toFinset) :
    velocity frequency (u t) k = 0 := by
  have above : (2:ℝ)^n < frequency k :=
    lt_of_not_ge (fun h => hk ((log_finite _).mem_toFinset.mpr h))
  simp [velocity, cut.support t ht k above]

theorem triad_load_cont (cut : LogCut (2^n) T Z u f) (R : ℝ) :
    ContinuousOn (triadLoad (2^n) u R) (Icc 0 T) := by
  unfold triadLoad
  refine continuousOn_finsetSum _ fun k _ => ?_
  by_cases h : R < frequency k ∧ frequency k ≤ 2*R
  · simp only [ite_eq_left h]
    have c : ContinuousOn (fun x => triadInput (2^n) (velocity frequency (u x)) k) (Icc 0 T) :=
      continuousOn_finsetSum _ fun q _ =>
        (continuousOn_const.mul (cut.path.vel.cont (k-q)).norm).mul (cut.path.vel.cont q).norm
    exact (c.pow 2).div_const _
  simp only [ite_eq_right h]
  exact continuousOn_const

theorem triad_load_flow (rule : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hr : 0 < R) :
    2*octaveFlow (2^n) u R t ≤ octaveDiss (2^n) u R t + triadLoad (2^n) u R t := by
  have phys := cut.physical data (by positivity) t ht
  unfold octaveFlow triFlow octaveDiss bandDiss triadLoad
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : R < frequency k ∧ frequency k ≤ 2*R
  · simp only [octaveWeight,ite_eq_left h,Real.sq_sqrt (frequency_nonneg k)]
    have point := rule (frequency k) _ _ _ (hr.trans h.1)
      (triad_input_row phys (off_grid cut ht) k)
    linarith only [point]
  simp [octaveWeight,h]

theorem triad_input_energy (cut : LogCut (2^n) T Z u f) (ht : t ∈ Icc (0:ℝ) T) :
    (∑ k ∈ (log_finite (2^n)).toFinset,
      triadInput (2^n) (velocity frequency (u t)) k ^ 2) ≤ logSize u t ^ 2 * viscRate (2^n) u t := by
  let v := velocity frequency (u t)
  refine le_trans ?_ (tri_convolution _ (off_grid cut ht))
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (triad_input_nonneg _ _ _) ?_ 2
  refine Finset.sum_le_sum fun q _ => ?_
  have small := (triad_altitude_le k q).trans (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small (norm_nonneg (v (k-q)))) (norm_nonneg (v q))).trans_eq
    (by dsimp [v]; ring)

theorem triad_load_size (cut : LogCut (2^n) T Z u f)
    (ht : t ∈ Icc (0:ℝ) T) (hr : 0 < R) :
    R * triadLoad (2^n) u R t ≤ logSize u t ^ 2 * viscRate (2^n) u t := by
  refine le_trans ?_ (triad_input_energy cut ht)
  rw [triadLoad, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i h
    rw [← mul_div_assoc,div_le_iff₀ (hr.trans h.1),mul_comm _ (frequency k)]
    exact mul_le_mul_of_nonneg_right h.1.le (sq_nonneg _)
  rw [mul_zero]
  exact sq_nonneg _

end PeriodicFlow
