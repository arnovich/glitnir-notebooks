import LipidPanel.Design
import LipidPanel.Flexible

/-! # Integer witnesses for different retention fractions

The witness records the corrected amounts themselves. Each transition
checks proportional increases across the features selected by e.
Their common multiplier for the step ending at t is β t / d.
-/

namespace LipidPanel

/-- Two row scales, a common denominator for the step multipliers,
their numerators, and both corrected panels. The entry β 0 is unused. -/
structure FlexPlan where
  v : ℕ → ℕ
  w : ℕ → ℕ
  d : ℕ
  β : ℕ → ℕ
  p : ℕ → Fin 10 → ℕ
  q : ℕ → Fin 10 → ℕ

namespace FlexPlan

variable (s : FlexPlan) (m : ℕ → Integers) (a : Fin 10 → ℕ)
variable {d : ℕ} (e : Fin d → Fin 10)

/-- Check rows 0 through n and the n transitions between them. The
monotonicity checks prevent truncation in natural-number subtraction. -/
def test (n L U : ℕ) : Bool :=
  decide (0 < s.d) &&
  ((List.finRange d).all fun j => decide (0 < a (e j))) &&
  ((List.range (n+1)).all fun t =>
    (decide (0 < s.v t) && decide (0 < s.w t)) &&
    (List.finRange d).all fun j =>
      let i := e j
      (decide (0 < (m t).pe i) && decide (0 < (m t).pg i)) &&
      (decide (L * s.v t * (m t).pe i ≤ s.p t i) &&
        decide (s.p t i ≤ U * s.v t * (m t).pe i)) &&
      (decide (L * a i * s.w t * (m t).pg i ≤ s.q t i) &&
        decide (s.q t i ≤ U * a i * s.w t * (m t).pg i))) &&
  (List.range n).all fun t =>
    decide (0 < s.β (t+1)) &&
    (List.finRange d).all fun j =>
      let i := e j
      decide (s.p t i ≤ s.p (t+1) i) && decide (s.q t i ≤ s.q (t+1) i) &&
      decide (s.d * (s.p (t+1) i - s.p t i) = s.β (t+1) * (s.q (t+1) i - s.q t i))

/-- The integer intervals give the required signal bounds, and the
checked step equalities hold in the reals with positive multipliers. -/
theorem valid {n L U : ℕ} {k : ℝ} (pos : 0 < L) (hk : k * L = U) (hk' : 1 ≤ k)
    (pass : s.test m a e n L U = true) :
    FlexReduced n k (Plan.gains a e) (Plan.takeRows m e) := by
  simp only [test, List.all_eq_true, List.mem_range, List.mem_finRange, forall_const,
    Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨hd, ha⟩, obs⟩, step⟩ := pass
  have gains (i : Fin d) : 0 < (a (e i) : ℝ) := Nat.cast_pos.mpr (ha i)
  refine ⟨hk', gains, fun t => ⟨fun i => (s.p t (e i) : ℝ), fun i => (s.q t (e i) : ℝ)⟩,
    ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨hv, hw⟩, read⟩ := obs t (Nat.lt_succ_of_le ht)
    let v := (L : ℝ) * s.v t
    let w := (L : ℝ) * s.w t
    have vp : 0 < v := mul_pos (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr hv)
    have wp : 0 < w := mul_pos (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr hw)
    have bounds (i : Fin d) :
        (v * (m t).pe (e i) ≤ s.p t (e i) ∧ (s.p t (e i) : ℝ) ≤ k * (v * (m t).pe (e i))) ∧
        ((a (e i) : ℝ) * (w * (m t).pg (e i)) ≤ s.q t (e i) ∧
          (s.q t (e i) : ℝ) ≤ k * (a (e i) * (w * (m t).pg (e i)))) := by
      obtain ⟨⟨_, lo, hi⟩, lo', hi'⟩ := read i
      have p := (Nat.cast_le (α := ℝ)).mpr lo
      have p' := (Nat.cast_le (α := ℝ)).mpr hi
      have q := (Nat.cast_le (α := ℝ)).mpr lo'
      have q' := (Nat.cast_le (α := ℝ)).mpr hi'
      simp only [Nat.cast_mul, ← hk] at p p' q q'
      unfold v w
      exact ⟨⟨p, by linarith only [p']⟩, by linarith only [q], by linarith only [q']⟩
    refine ⟨?_, v, w, vp, wp, bounds⟩
    intro i
    obtain ⟨pe, pg⟩ := (read i).1.1
    exact ⟨(mul_pos vp (Nat.cast_pos.mpr pe)).trans_le (bounds i).1.1,
      (mul_pos (gains i) (mul_pos wp (Nat.cast_pos.mpr pg))).trans_le (bounds i).2.1⟩
  · intro t ht
    have dp : 0 < (s.d : ℝ) := Nat.cast_pos.mpr hd
    obtain ⟨hb, check⟩ := step t ht
    refine ⟨(s.β (t+1) : ℝ) / s.d, div_pos (Nat.cast_pos.mpr hb) dp, ?_⟩
    intro i
    obtain ⟨⟨hp, hq⟩, eq⟩ := check i
    have realEq := congrArg (fun u : ℕ => (u : ℝ)) eq
    simp only [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub hq] at realEq
    refine ⟨Nat.cast_le.mpr hp, ?_⟩
    rw [div_mul_eq_mul_div, ← realEq, mul_div_cancel_left₀ _ dp.ne']

end FlexPlan
end LipidPanel
