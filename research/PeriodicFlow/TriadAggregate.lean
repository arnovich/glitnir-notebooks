import PeriodicFlow.SignedCost

/-! A geometric deduction from the sharp ordered pair capacities.
The fraction adapts to each triangle. Count both orders and retain
the cost of transfer against the direction of increasing weight. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped InnerProductSpace

/-- Largest fraction in [0,1] with δ |k| |q| ≤ |k-q|². If either
radius vanishes this is one and the capacity is zero. -/
def triadFraction (k q : RefGrid) :=
  if frequency k * frequency q ≤ frequency (k-q)^2 then 1
  else frequency (k-q)^2 / (frequency k * frequency q)

def triadCapacity (K : ℝ) (v : Spectrum) (k q : RefGrid) :=
  if signedWeight K k = signedWeight K q then 0
  else frequency (k-q) * Real.sqrt (frequency k * frequency q) *
    ‖v k‖ * ‖v (k-q)‖ * ‖v q‖ / 2

def triadTotal (H K : ℝ) (v : Spectrum) :=
  ∑ k ∈ (log_finite H).toFinset, ∑ q ∈ (log_finite H).toFinset, triadCapacity K v k q

def triadComparableMass (H K δ : ℝ) (v : Spectrum) :=
  ∑ k ∈ (log_finite H).toFinset, ∑ q ∈ (log_finite H).toFinset,
    if δ * (frequency k * frequency q) ≤ frequency (k-q)^2 then triadCapacity K v k q else 0

def triadPenalty (H K : ℝ) (v : Spectrum) :=
  ∑ k ∈ (log_finite H).toFinset, ∑ q ∈ (log_finite H).toFinset,
    triadFraction k q / 32 * triadCapacity K v k q

def triadReverse (H K : ℝ) (v : Spectrum) :=
  ∑ k ∈ (log_finite H).toFinset, ∑ q ∈ (log_finite H).toFinset,
    max 0 (-((signedWeight K k - signedWeight K q) * triExchange v k q))

def triadAggregate (H : ℝ) (u : ℝ → Spectrum) (t : ℝ) :=
  let v := velocity frequency (u t)
  triadTotal H (H/4) v - triadPenalty H (H/4) v - 2*triadReverse H (H/4) v -
    bandDiss H u (signedRoot (H/4)) t

theorem triad_fraction_spec (k q : RefGrid) :
    0 ≤ triadFraction k q ∧ triadFraction k q ≤ 1 ∧
      triadFraction k q * (frequency k * frequency q) ≤ frequency (k-q)^2 := by
  unfold triadFraction
  split
  · rename_i h
    exact ⟨zero_le_one,le_rfl,by rwa [one_mul]⟩
  rename_i h
  have large := lt_of_not_ge h
  have pos := (sq_nonneg _).trans_lt large
  exact ⟨div_nonneg (sq_nonneg _) pos.le,(div_le_one pos).mpr large.le,
    (div_mul_cancel₀ _ pos.ne').le⟩

theorem triad_capacity_zero {K : ℝ} {v : Spectrum} {k q : RefGrid}
    (equal : signedWeight K k = signedWeight K q) : triadCapacity K v k q = 0 :=
  ite_eq_left equal

theorem triad_capacity_nonneg (K : ℝ) (v : Spectrum) (k q : RefGrid) :
    0 ≤ triadCapacity K v k q := by
  have nn := frequency_nonneg (k-q)
  unfold triadCapacity
  split <;> positivity

theorem triad_penalty_lower (H K : ℝ) (v : Spectrum) {δ : ℝ} (_pos : 0 ≤ δ) (one : δ ≤ 1) :
    δ/32 * triadComparableMass H K δ v ≤ triadPenalty H K v := by
  unfold triadComparableMass triadPenalty
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun q _ => ?_
  split
  · rename_i comp
    refine mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ (by norm_num)) (triad_capacity_nonneg _ _ _ _)
    unfold triadFraction
    split
    · exact one
    rename_i h
    exact (le_div_iff₀ ((sq_nonneg _).trans_lt (lt_of_not_ge h))).mpr comp
  rw [mul_zero]
  exact mul_nonneg (div_nonneg (triad_fraction_spec _ _).1 (by norm_num))
    (triad_capacity_nonneg _ _ _ _)

theorem triad_aggregate_cont_of_modes {T : ℝ} {u : ℝ → Spectrum}
    (modes : ∀ k, ContinuousOn (fun t => velocity frequency (u t) k) (Icc 0 T))
    (H : ℝ) : ContinuousOn (triadAggregate H u) (Icc 0 T) := by
  let v := fun r => velocity frequency (u r)
  let K := H/4
  have c (k : RefGrid) : ContinuousOn (fun r => v r k) (Icc 0 T) := modes k
  have p (k q : RefGrid) : ContinuousOn (fun r => triadCapacity K (v r) k q) (Icc 0 T) := by
    by_cases h : signedWeight K k = signedWeight K q
    · simp only [triad_capacity_zero h]
      exact continuousOn_const
    simp only [triadCapacity,ite_eq_right h]
    exact (((continuousOn_const.mul (c k).norm).mul (c (k-q)).norm).mul (c q).norm).div_const 2
  have all : ContinuousOn (fun r => triadTotal H K (v r)) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ => p k q
  have loss : ContinuousOn (fun r => triadPenalty H K (v r)) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ =>
      continuousOn_const.mul (p k q)
  have rev : ContinuousOn (fun r => triadReverse H K (v r)) (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ => ?_
    have work : ContinuousOn (fun r => Complex.I * ⟪refVector k, v r (k-q)⟫_ℂ *
        ⟪v r k, v r q⟫_ℂ) (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_const.inner (c (k-q)))).mul ((c k).inner (c q))
    exact continuousOn_const.sup
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn work).neg).neg
  have l : ContinuousOn (bandDiss H u (signedRoot K)) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((c k).norm.pow 2)
  exact ((all.sub loss).sub (continuousOn_const.mul rev)).sub l

theorem triad_aggregate_cont {N T : ℝ} {u f : ℝ → Spectrum} {Z : Spectrum}
    (cut : LogCut N T Z u f) (H : ℝ) : ContinuousOn (triadAggregate H u) (Icc 0 T) :=
  triad_aggregate_cont_of_modes cut.path.vel.cont H

end PeriodicFlow
