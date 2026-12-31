import MissingBit.Model

/-! # The common information and the hidden bit

The nominal amplitude, multiplier and possible arrival time may all
be disclosed. Until the arrival time the two demands agree exactly.
-/

namespace MissingBit
open MeasureTheory Set
open scoped NNReal

/-- All fixed schedules are policies with state Lipschitz constant zero. -/
theorem Schedule.policy {v : ℝ → ℝ} (hv : Schedule v) : Policy (fixed v) :=
  ⟨fun _ _ => hv.1, fun t ht _ => hv.2 t ht, 0, fun t _ => LipschitzWith.const (v t)⟩

/-- In particular, the feedback obeys the same ceiling as the schedules. -/
theorem regulator_policy : Policy regulator := by
  constructor
  · intro m hm
    have hc : ContinuousOn (fun t => regulator t (m t)) horizon := by
      unfold regulator
      fun_prop
    exact hc.aestronglyMeasurable measurableSet_Icc
  · intro t _ m
    exact ⟨le_trans (by norm_num : (0 : ℝ) ≤ 41 / 5) (le_max_left _ _),
      max_le (by norm_num) (min_le_left _ _)⟩
  · refine ⟨155 / 2, fun _ _ => ?_⟩
    have hl : LipschitzWith (155 / 2) (fun m : ℝ => 72 / 5 - 155 / 2 * (m - 24 / 25)) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [Real.dist_eq, Real.dist_eq]
      push_cast
      rw [show 72 / 5 - 155 / 2 * (a - 24 / 25) - (72 / 5 - 155 / 2 * (b - 24 / 25)) =
        -(155 / 2) * (a - b) by ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 155 / 2)]
    exact (hl.const_min _).const_max _

theorem amplitude {q ρ : ℝ} (hq : q ∈ Icc (19 / 20) 1) (hρ : ρ ∈ Icc (99 / 100) (101 / 100)) :
    ρ * q ∈ Icc (1881 / 2000) (101 / 100) := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  constructor
  · linarith [mul_le_mul hρ.1 hq.1 (by norm_num) (by linarith [hρ.1] : 0 ≤ ρ)]
  · linarith [mul_le_mul hρ.2 hq.2 hq0 (by norm_num)]

theorem demand_load {α : ℝ} (hα : α ∈ Icc (1881 / 2000) (101 / 100)) (τ : ℝ) (bit : Bool) :
    Demand (load α τ bit) := by
  constructor
  · apply Measurable.aestronglyMeasurable
    unfold load
    cases bit
    · simp
    · simpa [Set.mem_Ici] using
        (Measurable.ite (measurableSet_Ici (a := τ)) (measurable_const (a := α))
          (measurable_const (a := (0 : ℝ))))
  · intro t _
    unfold load
    split
    · exact ⟨by linarith [hα.1], hα.2⟩
    · norm_num

theorem same_past (α τ t : ℝ) (ht : t < τ) :
    load α τ false t = load α τ true t := by
  simp [load, not_le.mpr ht]

end MissingBit
