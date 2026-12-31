import LipidTiming.Limits
import LipidTiming.Rows
import LipidTiming.Scaling

/-! # Whole-number witnesses for strict increment bounds

P and Q are positive amounts on the original ten columns. A selection
map specifies the columns in use. The measurement factor is U/L and
the strict comparison factor is K/J. All comparisons in the test use
natural numbers. The proof interprets them as inequalities over ℝ.
-/

namespace LipidTiming

/-- Two amount tables, a scale per row for each class, and one vector
of fixed PE-to-PG response ratios. -/
structure Boxes where
  P : ℕ → Fin 10 → ℕ
  Q : ℕ → Fin 10 → ℕ
  v : ℕ → ℕ
  w : ℕ → ℕ
  gain : Fin 10 → ℕ

namespace Boxes

variable (s : Boxes) (m : ℕ → Integers) {d : ℕ} (e : Fin d → Fin 10)

/-- Check n+1 readings and n transitions. Strict increase ensures that
neither natural-number subtraction truncates a negative difference. -/
def test (n L U J K : ℕ) : Bool :=
  ((List.finRange d).all fun j => decide (0 < s.gain (e j))) &&
  (((List.range (n+1)).all fun t =>
    decide (0 < s.v t ∧ 0 < s.w t) &&
    (List.finRange d).all fun j =>
      let i := e j
      decide (0 < s.P t i ∧ 0 < s.Q t i ∧
        (L * s.v t * (m t).pe i ≤ s.P t i ∧ s.P t i ≤ U * s.v t * (m t).pe i) ∧
        (L * s.w t * s.gain i * (m t).pg i ≤ s.Q t i ∧
          s.Q t i ≤ U * s.w t * s.gain i * (m t).pg i))) &&
  (List.range n).all fun t =>
    (List.finRange d).all fun j =>
      let i := e j
      let p := s.P (t+1) i - s.P t i
      let q := s.Q (t+1) i - s.Q t i
      decide (s.P t i < s.P (t+1) i ∧ s.Q t i < s.Q (t+1) i ∧
        J * p < K * q ∧ J * q < K * p))

private theorem reading {L U v g a p : ℕ} {k : ℝ} (hk : k * L = U) (hg : 0 < g)
    (bounds : L * v * g * a ≤ p ∧ p ≤ U * v * g * a) :
    (L : ℝ) * v * a ≤ 1 / (g : ℝ) * p ∧ 1 / (g : ℝ) * p ≤ k * (L * v * a) := by
  have pos : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have low := (Nat.cast_le (α := ℝ)).mpr bounds.1
  have high := (Nat.cast_le (α := ℝ)).mpr bounds.2
  simp only [Nat.cast_mul] at low high
  rw [← hk] at high
  rw [one_div, inv_mul_eq_div, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor
  · linarith only [low]
  · linarith only [high]

private theorem ratio {J K p q : ℕ} {D : ℝ} (hJ : 0 < J) (hd : D * J = K)
    (bound : J * p < K * q) : (p : ℝ) < D * q := by
  have h := (Nat.cast_lt (α := ℝ)).mpr bound
  rw [Nat.cast_mul, Nat.cast_mul, ← hd, mul_comm D, mul_assoc] at h
  exact (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hJ)).mp h

/-- A passing test exhibits one fixed calibration on the selected
columns. The PE response is one and the PG response is the reciprocal
of the stored gain. Both classes use the same factor k. -/
theorem valid {n L U J K : ℕ} {k D : ℝ} (hL : 0 < L) (hJ : 0 < J)
    (hk : k * L = U) (hd : D * J = K) (pass : s.test m e n L U J K = true) :
    ∃ (a b : Fin d → ℝ) (X : ℕ → Row (Fin d)),
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ t ≤ n, Positive (X t) ∧ Seen k a b (pullback e (fun t => (m t).read) t) (X t)) ∧
      ∀ t < n, Increases D (X t) (X (t+1)) := by
  simp only [test, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    List.mem_range, decide_eq_true_eq] at pass
  obtain ⟨gain, rows, step⟩ := pass
  let X (t : ℕ) : Row (Fin d) :=
    ⟨fun i => (s.P t (e i) : ℝ), fun i => (s.Q t (e i) : ℝ)⟩
  refine ⟨fun _ => 1, fun i => 1 / (s.gain (e i) : ℝ), X, fun _ => one_pos,
    fun i => one_div_pos.mpr (Nat.cast_pos.mpr (gain i)), ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨hv, hw⟩, obs⟩ := rows t (Nat.lt_succ_of_le ht)
    have pos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
    refine ⟨fun i => ⟨Nat.cast_pos.mpr (obs i).1, Nat.cast_pos.mpr (obs i).2.1⟩,
      _, _, mul_pos pos (Nat.cast_pos.mpr hv), mul_pos pos (Nat.cast_pos.mpr hw), ?_⟩
    intro i
    obtain ⟨_, _, pe, pg⟩ := obs i
    refine ⟨?_, reading hk (gain i) pg⟩
    have h := reading (v := s.v t) (a := (m t).pe (e i)) (p := s.P t (e i))
      hk (Nat.zero_lt_one) (by simpa only [mul_one] using pe)
    simpa only [X, pullback, Integers.read, Nat.cast_one, div_one] using h
  · intro t ht i
    obtain ⟨hp, hq, pe, pg⟩ := step t ht i
    have left := ratio hJ hd pe
    have right := ratio hJ hd pg
    simp only [Nat.cast_sub hp.le, Nat.cast_sub hq.le] at left right
    exact ⟨sub_pos.mpr (Nat.cast_lt.mpr hp), sub_pos.mpr (Nat.cast_lt.mpr hq), left, right⟩

end Boxes
end LipidTiming
