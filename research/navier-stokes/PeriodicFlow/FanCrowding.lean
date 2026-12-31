import PeriodicFlow.FanGeometry
import PeriodicFlow.TriadCrossing

/-! Separate short steps from the remaining outputs of each source.
An output count controls the latter, with a smaller cost per edge when the
exchange is nearly efficient. -/
namespace PeriodicFlow
open Finset
open scoped Classical

/-- Steps inside the ball whose fifth power matches the source budget. -/
def fanShort (η : ℝ) (k q : RefGrid) : Prop :=
  frequency (k-q)^5 ≤ η * frequency q ^ 4

/-- Pay for the whole outward short ball and just the selected longer steps. -/
theorem fan_union (S : Finset RefGrid) (A : RefGrid → RefGrid → Prop) {η L : ℝ}
    (he : 0 ≤ η) (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    (sparse : ∀ q, (∑ k ∈ S, fanWeight (fun k q => A k q ∧ ¬ fanShort η k q) k q) ≤
      L * frequency q ^ 4) (q : RefGrid) :
    (∑ k ∈ S, fanWeight A k q) ≤ (27*η+L) * frequency q ^ 4 := by
  have short := fan_ball he S (fun k q => frequency q ≤ frequency k ∧ fanShort η k q)
    (fun _ _ h => h.2) q
  rw [add_mul]
  refine le_trans ?_ (add_le_add short (sparse q))
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases keep : A k q
  · by_cases inside : fanShort η k q <;> simp [fanWeight,keep,ord k q keep,inside]
  simp only [fanWeight,keep,false_and,ite_false,add_zero]
  split <;> positivity

private theorem fan_count_weight (S : Finset RefGrid) (A : RefGrid → RefGrid → Prop)
    {C L : ℝ}
    (cap : ∀ k q, A k q → (min (frequency k - frequency q) (frequency q))^2 ≤
      C * frequency q ^ 2)
    (count : ∀ q, ((S.filter fun k => A k q).card : ℝ) * C ≤ L * frequency q ^ 2)
    (q : RefGrid) : (∑ k ∈ S, fanWeight A k q) ≤ L * frequency q ^ 4 := by
  unfold fanWeight
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ (C * frequency q ^ 2)
    (fun k hk => cap k q (mem_filter.mp hk).2)).trans ?_
  rw [nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (count q) (sq_nonneg _)).trans_eq (by ring)

/-- Each edge costs at most the squared source frequency. -/
theorem fan_sparse (S : Finset RefGrid) (A : RefGrid → RefGrid → Prop) {L : ℝ}
    (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    (count : ∀ q, ((S.filter fun k => A k q).card : ℝ) ≤ L * frequency q ^ 2)
    (q : RefGrid) : (∑ k ∈ S, fanWeight A k q) ≤ L * frequency q ^ 4 := by
  refine fan_count_weight S A (C := 1) ?_ (fun p => by simpa using count p) q
  intro k p h
  rw [one_mul]
  exact pow_le_pow_left₀ (le_min (sub_nonneg.mpr (ord k p h)) (frequency_nonneg _))
    (min_le_right _ _) 2

theorem fan_capped_loss (rule : TriadComparableRule) {V : Spectrum}
    (phys : PhysicalData V) (K : ℝ) (k q : RefGrid) {ε : ℝ}
    (ord : frequency q ≤ frequency k) (near : 1-ε ≤ triadEfficiency K V k q) :
    (min (frequency k - frequency q) (frequency q))^2 ≤ 128*ε * frequency q ^ 2 := by
  let x := frequency k
  let y := frequency q
  have hy : 0 ≤ y := frequency_nonneg q
  change y ≤ x at ord
  change (min (x-y) y)^2 ≤ 128*ε * y^2
  rcases hy.eq_or_lt with zero | pos
  · rw [← zero] at ord ⊢
    simp [min_eq_right ord]
  have hx : 0 < x := pos.trans_le ord
  have step : (x-y)^2 ≤ 32*x^2*ε :=
    (triad_step_loss rule phys K k q hx le_rfl ord).trans
      (mul_le_mul_of_nonneg_left (by linarith only [near]) (by positivity))
  have gap := sub_nonneg.mpr ord
  have scaled : min (x-y) y * x ≤ 2*y*(x-y) := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left (x-y) y) hy,
      mul_le_mul_of_nonneg_right (min_le_right (x-y) y) gap]
  have sq := pow_le_pow_left₀ (mul_nonneg (le_min gap hy) hx.le) scaled 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
  linarith only [sq,mul_le_mul_of_nonneg_left step (sq_nonneg y)]

/-- Nearly efficient edges cost at most 128 times the allowed deficit
in units of squared source frequency. The taper may vary from edge to edge. -/
theorem fan_sparse_near (rule : TriadComparableRule) {V : Spectrum} (phys : PhysicalData V)
    (S : Finset RefGrid) (A : RefGrid → RefGrid → Prop) {ε L : ℝ}
    (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    (near : ∀ k q, A k q → ∃ K, 1-ε ≤ triadEfficiency K V k q)
    (count : ∀ q, ((S.filter fun k => A k q).card : ℝ) * (128*ε) ≤ L * frequency q ^ 2)
    (q : RefGrid) : (∑ k ∈ S, fanWeight A k q) ≤ L * frequency q ^ 4 := by
  refine fan_count_weight S A ?_ count q
  intro k p h
  obtain ⟨K,high⟩ := near k p h
  exact fan_capped_loss rule phys K k p (ord k p h) high

end PeriodicFlow
