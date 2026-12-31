import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Ring
import LipidTiming.Increases

/-! # From positive increments to matched incoming compositions

For any prescribed retention sequence in (0,1), multiply row t by the
product of the preceding retention weights. Its excess over the retained
part of row t−1 is now a common multiple of the original increment.

A final common scale shrinks all rows and arrivals simultaneously.
The two incoming remainders then lie in (1/D,1], which makes their
ratio strictly less than D in either direction.
-/

namespace LipidTiming
noncomputable section

variable {ι : Type*}

private def scale (c : ℝ) (x : Row ι) : Row ι :=
  ⟨fun i => c * x.pe i, fun i => c * x.pg i⟩

private theorem scale_seen {a b : ι → ℝ} {m x : Row ι} {c k : ℝ}
    (hc : 0 < c) (h : Seen k a b m x) : Seen k a b m (scale c x) := by
  obtain ⟨v, w, hv, hw, bounds⟩ := h
  have lift {p q u f : ℝ} (read : p * q ≤ f * u ∧ f * u ≤ k * (p * q)) :
      c * p * q ≤ f * (c * u) ∧ f * (c * u) ≤ k * (c * p * q) := by
    rw [mul_assoc c p q, mul_left_comm f c, mul_left_comm k c]
    exact ⟨mul_le_mul_of_nonneg_left read.1 hc.le, mul_le_mul_of_nonneg_left read.2 hc.le⟩
  exact ⟨_, _, mul_pos hc hv, mul_pos hc hw, fun i => ⟨lift (bounds i).1, lift (bounds i).2⟩⟩

private theorem scale_between {c D x y : ℝ} (hc : 0 < c) (h : Between D x y) :
    Between D (c * x) (c * y) := by
  obtain ⟨hx, hy, hxy, hyx⟩ := h
  refine ⟨mul_pos hc hx, mul_pos hc hy, ?_, ?_⟩
  · rw [mul_left_comm D c]
    exact mul_lt_mul_of_pos_left hxy hc
  · rw [mul_left_comm D c]
    exact mul_lt_mul_of_pos_left hyx hc

variable [Fintype ι]

private def size (x : Row ι) : ℝ :=
  max (∑ i, x.pe i) (∑ i, x.pg i)

/-- Two finite families of rows can be given distinct positive upper
bounds on their totals using a single positive multiplier. -/
private theorem shrink (n : ℕ) (x z : ℕ → Row ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ (∀ t ≤ n, size (scale c (x t)) < 1) ∧
      ∀ t < n, size (scale c (z t)) < δ := by
  obtain ⟨A, hA⟩ := Finite.bddAbove_range fun t : Fin (n+1) => size (x t)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range fun t : Fin n => size (z t) / δ
  obtain ⟨C, hC⟩ := exists_gt (max 0 (max A B))
  have pos := (le_max_left _ _).trans_lt hC
  have cap := (le_max_right _ _).trans_lt hC
  have row (y : Row ι) (d : ℝ) (h : size y < C * d) : size (scale C⁻¹ y) < d := by
    unfold size scale
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_max_of_nonneg _ _ (inv_pos.mpr pos).le]
    exact (inv_mul_lt_iff₀ pos).mpr h
  refine ⟨C⁻¹, inv_pos.mpr pos, fun t ht => row _ _ ?_, fun t ht => row _ _ ?_⟩
  · rw [mul_one]
    exact (hA (Set.mem_range_self (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (n+1)))).trans_lt
      ((le_max_left A B).trans_lt cap)
  · apply (div_lt_iff₀ hδ).mp
    exact (hB (Set.mem_range_self (⟨t, ht⟩ : Fin n))).trans_lt
      ((le_max_right A B).trans_lt cap)

/-- If both displayed totals are below 1−1/D, the unobserved parts
automatically satisfy the two strict comparisons. -/
private theorem matched_of_small {D : ℝ} {z : Row ι} (hd : 1 < D)
    (bounds : ∀ i, Between D (z.pe i) (z.pg i)) (small : size z < 1 - 1 / D) :
    Matched D z := by
  have pos := zero_lt_one.trans hd
  have rest {f : ι → ℝ} (hf : ∀ i, 0 < f i) (sum : (∑ i, f i) < 1 - 1 / D) :
      0 < 1 - ∑ i, f i ∧ 1 - ∑ i, f i ≤ 1 ∧ 1 < D * (1 - ∑ i, f i) := by
    have low := lt_sub_comm.mp sum
    exact ⟨(one_div_pos.mpr pos).trans low, sub_le_self _ (Finset.sum_nonneg fun i _ =>
      (hf i).le), (div_lt_iff₀' pos).mp low⟩
  have pe := rest (fun i => (bounds i).1) (max_lt_iff.mp small).1
  have pg := rest (fun i => (bounds i).2.1) (max_lt_iff.mp small).2
  exact ⟨bounds, pe.1, pg.1, pe.2.1.trans_lt pg.2.2, pg.2.1.trans_lt pe.2.2⟩

private theorem recombine (c R x y : ℝ) {r : ℝ} (hr : r < 1) :
    c * (r * R * y) =
      r * (c * (R * x)) + (1 - r) * (c * (r * R / (1 - r) * (y - x))) := by
  rw [mul_left_comm (1 - r) c, ← mul_assoc (1 - r), mul_div_cancel₀ _ (sub_pos.mpr hr).ne']
  ring

/-- Preserve the observations and the two feature-wise bounds for every
prescribed interior retention sequence. The incoming remainders satisfy
the same bounds as the measured coordinates. -/
theorem scale_rows {n : ℕ} {a b : ι → ℝ} {m X : ℕ → Row ι} {r : ℕ → ℝ} {k D : ℝ}
    (hd : 1 < D) (hx : ∀ t ≤ n, Positive (X t) ∧ Seen k a b (m t) (X t))
    (inc : ∀ t < n, Increases D (X t) (X (t+1)))
    (hr : ∀ t < n, 0 < r t ∧ r t < 1) :
    ∃ Y z : ℕ → Row ι, (∀ t ≤ n, Interior (Y t) ∧ Seen k a b (m t) (Y t)) ∧
      ∀ t < n, Matched D (z t) ∧ Replaced (r t) (Y t) (Y (t+1)) (z t) := by
  let R : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 1 fun t old => r t * old
  have positive (t : ℕ) (ht : t ≤ n) : 0 < R t := by
    induction t with
    | zero => exact one_pos
    | succ t ih => exact mul_pos (hr t ht).1 (ih (Nat.le_of_succ_le ht))
  let Y (t : ℕ) := scale (R t) (X t)
  let Δ (t : ℕ) : Row ι :=
    ⟨fun i => (X (t+1)).pe i - (X t).pe i, fun i => (X (t+1)).pg i - (X t).pg i⟩
  let z (t : ℕ) := scale (R (t+1) / (1 - r t)) (Δ t)
  have room : 0 < 1 - 1 / D := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hd)).mpr hd)
  obtain ⟨c, hc, samples, arrivals⟩ := shrink n Y z room
  refine ⟨fun t => scale c (Y t), fun t => scale c (z t), ?_, ?_⟩
  · intro t ht
    obtain ⟨pos, seen⟩ := hx t ht
    have hR := positive t ht
    obtain ⟨pe, pg⟩ := max_lt_iff.mp (samples t ht)
    exact ⟨⟨⟨fun i => mul_pos hc (mul_pos hR (pos i).1), pe⟩,
            ⟨fun i => mul_pos hc (mul_pos hR (pos i).2), pg⟩⟩,
      scale_seen hc (scale_seen hR seen)⟩
  · intro t ht
    have h := (hr t ht).2
    have hz := div_pos (positive (t+1) ht) (sub_pos.mpr h)
    refine ⟨matched_of_small hd (fun i => ?_) (arrivals t ht), fun i => ?_⟩
    · exact scale_between hc (scale_between hz (inc t ht i))
    · exact ⟨recombine c (R t) ((X t).pe i) ((X (t+1)).pe i) h,
        recombine c (R t) ((X t).pg i) ((X (t+1)).pg i) h⟩

end
end LipidTiming
