import PeriodicFlow.AnnulusPair

/-! Control a family of outward enstrophy exchanges by the sum of squared
radial gaps at each source, capping each gap at the source radius. -/
noncomputable section
namespace PeriodicFlow
open Set

/-- Squared radial gap capped at the squared source frequency. -/
def fanWeight (A : RefGrid → RefGrid → Prop) (k q : RefGrid) : ℝ := by
  classical
  exact if A k q then (min (frequency k - frequency q) (frequency q))^2 else 0

/-- Signed enstrophy exchange for a single pair. -/
def fanWork (V : Spectrum) (k q : RefGrid) : ℝ :=
  (frequency k^2 - frequency q^2) * triExchange V k q

/-- Total absolute work of the selected pairs inside the cutoff. -/
def fanAbs (N : ℝ) (A : RefGrid → RefGrid → Prop) (V : Spectrum) : ℝ := by
  classical
  exact ∑ k ∈ (log_finite N).toFinset, ∑ q ∈ (log_finite N).toFinset,
    if A k q then |fanWork V k q| else 0

theorem fanAbs_nonneg (N : ℝ) (A : RefGrid → RefGrid → Prop) (V : Spectrum) :
    0 ≤ fanAbs N A V := by
  unfold fanAbs
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun q _ => ?_
  split <;> positivity

/-- Selecting fewer pairs can only decrease the total absolute work. -/
theorem fanAbs_mono (N : ℝ) (V : Spectrum) {A C : RefGrid → RefGrid → Prop}
    (sub : ∀ k q, A k q → C k q) : fanAbs N A V ≤ fanAbs N C V := by
  unfold fanAbs
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun q _ => ?_
  split
  · rename_i h
    rw [ite_eq_left (sub k q h)]
  · split <;> positivity

private theorem fan_gap {x y : ℝ} (hy : 0 ≤ y) (ord : y ≤ x) :
    (x^2 - y^2) * y ≤ 2*x^2 * min (x-y) y := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg x, sq_nonneg y]) hy)
  have hx := hy.trans ord
  have sum : x+y ≤ 2*x := by linarith only [ord]
  have bd : (x+y)*y ≤ 2*x^2 := by
    exact (mul_le_mul sum ord hy (by positivity)).trans_eq (by ring)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right bd (sub_nonneg.mpr ord))

theorem fan_pair {V : Spectrum} (data : PhysicalData V) {k q : RefGrid}
    (ord : frequency q ≤ frequency k) :
    |fanWork V k q| ≤ (frequency k^2*‖V k‖ * ‖V (k-q)‖) *
      (2 * min (frequency k - frequency q) (frequency q) * ‖V q‖) := by
  have qn := frequency_nonneg q
  have diff := sub_nonneg.mpr (pow_le_pow_left₀ qn ord 2)
  rw [fanWork,abs_mul,abs_of_nonneg diff]
  refine (mul_le_mul_of_nonneg_left (tri_kernel data k q) diff).trans ?_
  have bd := mul_le_mul_of_nonneg_right (fan_gap qn ord)
    (show 0 ≤ ‖V k‖ * ‖V (k-q)‖ * ‖V q‖ by positivity)
  exact le_trans (le_of_eq (by ring)) (bd.trans_eq (by ring))

/-- A bound on the squared gaps at each source controls all the selected
work, even if the selection depends on the state at time t. -/
theorem fan_rate {N T t B : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) (A : RefGrid → RefGrid → Prop)
    (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    (load : ∀ q, (∑ k ∈ (log_finite N).toFinset, fanWeight A k q) ≤ B * frequency q ^ 4) :
    (fanAbs N A (velocity frequency (u t)))^2 ≤
      4 * B * logKinetic N Z * (residenceViscosity N u t)^2 := by
  classical
  let S := (log_finite N).toFinset
  let V := velocity frequency (u t)
  have support (k : RefGrid) (hk : k ∉ S) : V k = 0 := by
    have out : N < frequency k :=
      lt_of_not_ge (fun bad => hk ((log_finite N).mem_toFinset.mpr bad))
    simp [V, velocity, cut.support t ht k out]
  have en : 0 ≤ logKinetic N Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have energy : (∑ k ∈ S, ‖V k‖ ^ 2) ≤ Real.sqrt (logKinetic N Z) ^ 2 := by
    rw [Real.sq_sqrt en]
    exact cut.decay data hn t ht
  let a := fun k q => frequency k^2 * ‖V k‖ * ‖V (k-q)‖
  let b := fun k q => if A k q then 2 * min (frequency k - frequency q) (frequency q) * ‖V q‖
    else 0
  have capA : (∑ k ∈ S, ∑ q ∈ S, a k q ^ 2) ≤ residenceViscosity N u t * logKinetic N Z := by
    rw [residenceViscosity, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have shift : (∑ q ∈ S, ‖V (k-q)‖^2) ≤ Real.sqrt (logKinetic N Z) ^ 2 :=
      annulus_shift support energy (Equiv.subLeft k)
    rw [Real.sq_sqrt en] at shift
    refine le_trans ?_ (mul_le_mul_of_nonneg_left shift (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by unfold a V; exact le_of_eq (by ring)
  have capB : (∑ k ∈ S, ∑ q ∈ S, b k q ^ 2) ≤ 4 * B * residenceViscosity N u t := by
    have eq (k q) : b k q ^ 2 = fanWeight A k q * (2 * ‖V q‖)^2 := by
      unfold b fanWeight
      split <;> ring
    rw [Finset.sum_comm, residenceViscosity, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [eq, ← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (load q) (sq_nonneg _)).trans_eq ?_
    unfold V
    ring
  refine le_trans ?_ ((annulus_cauchy S a b capA capB).trans_eq (by ring))
  apply pow_le_pow_left₀ (fanAbs_nonneg _ _ _)
  unfold fanAbs
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun q _ => ?_
  unfold b
  split
  · rename_i h
    exact fan_pair (cut.physical data hn t ht) (ord k q h)
  · simp

end PeriodicFlow
