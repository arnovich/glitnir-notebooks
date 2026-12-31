import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import LipidTiming.Increases

/-! # Turning aligned readings into bounded increments

Only rows after the first have to align. At each such row, raise the
smaller corrected reading towards the larger one within its permitted
interval. The two adjusted readings satisfy strict comparisons with
factor D. These comparisons persist for successive differences when
the new row is sufficiently large relative to its predecessor.
-/

namespace LipidTiming
noncomputable section

/-- Fixed gains and positive class scales put every pair of corrected
readings after the first row strictly within a factor Q. -/
def Aligned {ι : Type*} (n : ℕ) (Q : ℝ) (m : ℕ → Row ι) : Prop :=
  ∃ (a b : ι → ℝ) (v w : ℕ → ℝ), (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
    ∀ t, 0 < t → t ≤ n → 0 < v t ∧ 0 < w t ∧ ∀ i,
      Between Q (v t * (m t).pe i / a i) (w t * (m t).pg i / b i)

namespace Aligned

variable {ι : Type*} {k D : ℝ}

private def adjust (k p q : ℝ) := min (k * p) (max p q)

private theorem lower {p q : ℝ} (hk : 1 ≤ k) (hp : 0 < p) :
    p ≤ adjust k p q :=
  le_min (le_mul_of_one_le_left hp.le hk) (le_max_left _ _)

/-- The adjusted value stays in its measurement interval even after
the entire row is multiplied by a common positive number c. -/
private theorem reading {l c v m a : ℝ} (q : ℝ) (hl : 1 ≤ l) (hk : l ≤ k)
    (hc : 0 < c) (hv : 0 < v) (hm : 0 < m) (ha : 0 < a) :
    let x := adjust l (v * m / a) q
    0 < c * x ∧ (c * v * m ≤ a * (c * x) ∧ a * (c * x) ≤ k * (c * v * m)) := by
  let x := adjust l (v * m / a) q
  have pos := div_pos (mul_pos hv hm) ha
  have lo : v * m / a ≤ x := lower hl pos
  have hi : x ≤ k * (v * m / a) :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hk pos.le)
  rw [← mul_div_assoc] at hi
  refine ⟨mul_pos hc (pos.trans_le lo), ?_⟩
  rw [mul_assoc c v, mul_left_comm a c, mul_left_comm k c]
  exact ⟨mul_le_mul_of_nonneg_left ((div_le_iff₀' ha).mp lo) hc.le,
    mul_le_mul_of_nonneg_left ((le_div_iff₀' ha).mp hi) hc.le⟩

private theorem close {p q : ℝ} (hk : 1 ≤ k) (hd : 1 < D) (h : Between (k*D) p q) :
    Between D (adjust k p q) (adjust k q p) := by
  have pos := zero_lt_one.trans hd
  have side {x y : ℝ} (hy : 0 < y) (bound : x < k * D * y) :
      adjust k x y < D * adjust k y x := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    unfold adjust
    rw [mul_min_of_nonneg _ _ pos.le, lt_min_iff, max_comm y x]
    have pmax := hy.trans_le (le_max_right x y)
    refine ⟨max_lt_iff.mpr ⟨?_, ?_⟩, lt_mul_of_one_lt_left pmax hd⟩
    · rw [← mul_assoc, mul_comm D]
      exact bound
    · exact lt_of_le_of_lt (le_mul_of_one_le_left hy.le hk)
        (lt_mul_of_one_lt_left (mul_pos (zero_lt_one.trans_le hk) hy) hd)
  obtain ⟨hp, hq, a, b⟩ := h
  exact ⟨hp.trans_le (lower hk hp), hq.trans_le (lower hk hq), side hq a, side hp b⟩

/-- For old amounts x,y and new amounts p,q, these four quotients
are the thresholds for the four strict inequalities in Between. -/
private def threshold (D x y p q : ℝ) : ℝ :=
  max (max (x / p) (y / q))
    (max ((D * y - x) / (D * q - p)) ((D * x - y) / (D * p - q)))

private theorem increase {C x y p q : ℝ} (h : Between D p q)
    (large : threshold D x y p q < C) : Between D (C * p - x) (C * q - y) := by
  obtain ⟨hp, hq, hpq, hqp⟩ := h
  simp only [threshold, max_lt_iff] at large
  obtain ⟨⟨a, b⟩, c, d⟩ := large
  have left := (div_lt_iff₀ (sub_pos.mpr hpq)).mp c
  have right := (div_lt_iff₀ (sub_pos.mpr hqp)).mp d
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hp).mp a), sub_pos.mpr ((div_lt_iff₀ hq).mp b),
    by linarith only [left], by linarith only [right]⟩

private def amplify (C : ℝ) (x : ℕ → Row ι) (t : ℕ) : Row ι :=
  ⟨fun i => C ^ t * (x t).pe i, fun i => C ^ t * (x t).pg i⟩

/-- Finiteness lets the same multiplier work for every gap and feature. -/
private theorem geometric [Fintype ι] {n : ℕ} (x : ℕ → Row ι)
    (h : ∀ t < n, ∀ i, Between D ((x (t+1)).pe i) ((x (t+1)).pg i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t < n, Increases D (amplify C x t) (amplify C x (t+1)) := by
  let f (t : ℕ) (i : ι) :=
    threshold D ((x t).pe i) ((x t).pg i) ((x (t+1)).pe i) ((x (t+1)).pg i)
  obtain ⟨B, bound⟩ := Finite.bddAbove_range fun j : Fin n × ι => f j.1 j.2
  obtain ⟨C, hC⟩ := exists_gt (max 1 B)
  have hc := zero_lt_one.trans ((le_max_left _ _).trans_lt hC)
  refine ⟨C, hc, fun t ht i => ?_⟩
  have large : f t i < C :=
    (bound (Set.mem_range_self ((⟨t, ht⟩, i) : Fin n × ι))).trans_lt
      ((le_max_right _ _).trans_lt hC)
  obtain ⟨hp, hq, left, right⟩ := increase (h t ht i) large
  have pos := pow_pos hc t
  simp only [amplify, pow_succ, mul_assoc (C ^ t), ← mul_sub]
  refine ⟨mul_pos pos hp, mul_pos pos hq, ?_, ?_⟩
  · rw [mul_left_comm D]
    exact mul_lt_mul_of_pos_left left pos
  · rw [mul_left_comm D]
    exact mul_lt_mul_of_pos_left right pos

/-- Alignment strictly within kD on every row after the first yields
a positive trace with observation factor k and strict increment bounds D. -/
theorem design [Fintype ι] {n : ℕ} {k D : ℝ} {m : ℕ → Row ι}
    (h : Aligned n (k * D) m) (hk : 1 ≤ k) (hd : 1 < D) (hm : ∀ t ≤ n, Positive (m t)) :
    ∃ (a b : ι → ℝ) (X : ℕ → Row ι), (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ t ≤ n, Positive (X t) ∧ Seen k a b (m t) (X t)) ∧
      ∀ t < n, Increases D (X t) (X (t+1)) := by
  obtain ⟨a, b, v, w, ha, hb, aligned⟩ := h
  -- Use unit scales and an exact reading at the first row.
  let V : ℕ → ℝ | 0 => 1 | t+1 => v (t+1)
  let W : ℕ → ℝ | 0 => 1 | t+1 => w (t+1)
  let L : ℕ → ℝ | 0 => 1 | _+1 => k
  let p (t : ℕ) (i : ι) := V t * (m t).pe i / a i
  let q (t : ℕ) (i : ι) := W t * (m t).pg i / b i
  let x (t : ℕ) : Row ι :=
    ⟨fun i => adjust (L t) (p t i) (q t i), fun i => adjust (L t) (q t i) (p t i)⟩
  have later (t : ℕ) (ht : t < n) (i : ι) :
      Between D ((x (t+1)).pe i) ((x (t+1)).pg i) :=
    close hk hd ((aligned (t+1) (Nat.zero_lt_succ t) ht).2.2 i)
  obtain ⟨C, hc, step⟩ := geometric x later
  refine ⟨a, b, amplify C x, ha, hb, fun t ht => ?_, step⟩
  have scales : 0 < V t ∧ 0 < W t ∧ 1 ≤ L t ∧ L t ≤ k := by
    cases t with
    | zero => exact ⟨one_pos, one_pos, le_rfl, hk⟩
    | succ t =>
      obtain ⟨hv, hw, _⟩ := aligned (t+1) (Nat.zero_lt_succ t) ht
      exact ⟨hv, hw, hk, le_rfl⟩
  obtain ⟨hv, hw, lo, hi⟩ := scales
  have pos := pow_pos hc t
  have pe (i : ι) := reading (q t i) lo hi pos hv (hm t ht i).1 (ha i)
  have pg (i : ι) := reading (p t i) lo hi pos hw (hm t ht i).2 (hb i)
  exact ⟨fun i => ⟨(pe i).1, (pg i).1⟩, _, _, mul_pos pos hv, mul_pos pos hw,
    fun i => ⟨(pe i).2, (pg i).2⟩⟩

end Aligned
end
end LipidTiming
