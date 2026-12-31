import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Prod
import LipidTiming.Basis

/-! # Exact readings at any prescribed interior retention weights

In each class, remove the fixed feature gains. Choose one geometric
multiplier large enough for each new amount to exceed the retained part
of its predecessor. Then shrink the whole trace to leave room for an
unobserved remainder in every sample and every incoming composition.

The two classes use the same retention weights. Their incoming
compositions over a gap may differ.
-/

namespace LipidTiming
noncomputable section

/-- A positive strict upper bound exists even for an empty family. -/
private theorem above {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, f i < B := by
  obtain ⟨b, hb⟩ := Finite.bddAbove_range f
  obtain ⟨B, hB⟩ := exists_gt (max 0 b)
  exact ⟨B, (le_max_left _ _).trans_lt hB,
    fun i => (hb (Set.mem_range_self i)).trans_lt ((le_max_right _ _).trans_lt hB)⟩

variable {ι : Type*} [Fintype ι] {n : ℕ} {r : ℕ → ℝ}

/-- The first row needs mass below one. Each later row can be made
smaller than the entire weight available for new material in its gap. -/
private def limit (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => 1 - r t

/-- Fit one class with positive row scales and a strict increase above
the retained amount in every measured coordinate. -/
private theorem scaled {a : ι → ℝ} {m : ℕ → ι → ℝ}
    (ha : ∀ i, 0 < a i) (hm : ∀ t ≤ n, ∀ i, 0 < m t i)
    (hr : ∀ t < n, 0 < r t ∧ r t < 1) :
    ∃ x : ℕ → ι → ℝ,
      (∀ t ≤ n, Inside (x t) ∧ ∃ v : ℝ, 0 < v ∧ ∀ i, a i * x t i = v * m t i) ∧
      ∀ t < n, (∀ i, r t * x t i < x (t+1) i) ∧ (∑ i, x (t+1) i) < 1 - r t := by
  let w (t : ℕ) (i : ι) := m t i / a i
  have pos (t : ℕ) (ht : t ≤ n) (i : ι) : 0 < w t i :=
    div_pos (hm t ht i) (ha i)
  obtain ⟨R, hR, growth⟩ := above fun p : Fin n × ι =>
    r p.1 * w p.1 p.2 / w (p.1.val + 1) p.2
  let y (t : ℕ) (i : ι) := R ^ t * w t i
  have increase (t : ℕ) (ht : t < n) (i : ι) : r t * y t i < y (t+1) i := by
    have h : r t * w t i < R * w (t+1) i :=
      (div_lt_iff₀ (pos (t+1) ht i)).mp (growth (⟨t, ht⟩, i))
    unfold y
    rw [pow_succ, mul_assoc (R ^ t), mul_left_comm (r t)]
    exact mul_lt_mul_of_pos_left h (pow_pos hR _)
  have cap (t : ℕ) (ht : t ≤ n) : 0 < limit r t ∧ limit r t ≤ 1 := by
    cases t with
    | zero => exact ⟨one_pos, le_rfl⟩
    | succ t => exact ⟨sub_pos.mpr (hr t ht).2, sub_le_self _ (hr t ht).1.le⟩
  obtain ⟨C, hC, bound⟩ := above fun t : Fin (n+1) => (∑ i, y t i) / limit r t
  let x (t : ℕ) (i : ι) := y t i / C
  have small (t : ℕ) (ht : t ≤ n) : (∑ i, x t i) < limit r t := by
    unfold x
    rw [← Finset.sum_div, div_lt_iff₀ hC, mul_comm (limit r t)]
    exact (div_lt_iff₀ (cap t ht).1).mp (bound ⟨t, Nat.lt_succ_of_le ht⟩)
  refine ⟨x, fun t ht => ?_, fun t ht => ⟨fun i => ?_, small (t+1) ht⟩⟩
  · refine ⟨⟨fun i => div_pos (mul_pos (pow_pos hR t) (pos t ht i)) hC,
      (small t ht).trans_le (cap t ht).2⟩, R ^ t / C, div_pos (pow_pos hR t) hC, ?_⟩
    intro i
    unfold x y w
    rw [← mul_div_assoc, mul_left_comm (a i), mul_div_cancel₀ _ (ha i).ne',
      div_mul_eq_mul_div]
  · unfold x
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hC).mpr (increase t ht i)

/-- The measured incoming shares are the excesses divided by the new
weight. Their sum is strictly below one by the bound on the next row. -/
private def incoming (r : ℕ → ℝ) (x : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  (x (t+1) i - r t * x t i) / (1 - r t)

private theorem incoming_inside {t : ℕ} {x : ℕ → ι → ℝ}
    (hr : 0 < r t ∧ r t < 1) (hx : Inside (x t))
    (h : (∀ i, r t * x t i < x (t+1) i) ∧ (∑ i, x (t+1) i) < 1 - r t) :
    Inside (incoming r x t) := by
  have pos := sub_pos.mpr hr.2
  refine ⟨fun i => div_pos (sub_pos.mpr (h.1 i)) pos, ?_⟩
  unfold incoming
  rw [← Finset.sum_div, div_lt_one pos, Finset.sum_sub_distrib]
  exact (sub_le_self _ (Finset.sum_nonneg fun i _ =>
    (mul_pos hr.1 (hx.1 i)).le)).trans_lt h.2

omit [Fintype ι] in
private theorem restore {t : ℕ} (ht : r t < 1) (x : ℕ → ι → ℝ) (i : ι) :
    x (t+1) i = r t * x t i + (1 - r t) * incoming r x t i := by
  unfold incoming
  rw [mul_div_cancel₀ _ (sub_pos.mpr ht).ne', add_sub_cancel]

/-- Every finite positive table has an exact fit for any fixed positive
feature responses and any prescribed sequence of shared retention
weights strictly between zero and one. -/
theorem exact_rows {a b : ι → ℝ} {m : ℕ → Row ι} {r : ℕ → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hm : ∀ t ≤ n, Positive (m t))
    (hr : ∀ t < n, 0 < r t ∧ r t < 1) :
    ∃ X z : ℕ → Row ι, (∀ t ≤ n, Interior (X t) ∧ Seen 1 a b (m t) (X t)) ∧
      ∀ t < n, Interior (z t) ∧ Replaced (r t) (X t) (X (t+1)) (z t) := by
  obtain ⟨p, pe, dp⟩ := scaled (m := fun t => (m t).pe) ha (fun t ht i => (hm t ht i).1) hr
  obtain ⟨q, pg, dq⟩ := scaled (m := fun t => (m t).pg) hb (fun t ht i => (hm t ht i).2) hr
  refine ⟨fun t => ⟨p t, q t⟩, fun t => ⟨incoming r p t, incoming r q t⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨hp, v, hv, pv⟩ := pe t ht
    obtain ⟨hq, w, hw, qw⟩ := pg t ht
    refine ⟨⟨hp, hq⟩, v, w, hv, hw, fun i => ?_⟩
    simp only [pv i, qw i, one_mul, le_refl, and_self]
  · intro t ht
    exact ⟨⟨incoming_inside (hr t ht) (pe t ht.le).1 (dp t ht),
            incoming_inside (hr t ht) (pg t ht.le).1 (dq t ht)⟩,
      fun i => ⟨restore (hr t ht).2 p i, restore (hr t ht).2 q i⟩⟩

end
end LipidTiming
