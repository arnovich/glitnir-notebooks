import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import LipidPanel.Greedy
import LipidPanel.Rows

/-! # Exact arithmetic for a positive fit

For a construction without resets, take a fixed feature offset G−E.
Instead of working with signed numbers, shift every PE interval by E
and every PG interval by G. Now their overlap describes one common
amount. Use integer lower and upper multipliers L,U for k=U/L.
-/

namespace LipidPanel
noncomputable section

/-- Row multipliers and the two nonnegative pieces of a feature offset. -/
structure Plan where
  v : ℕ → ℕ
  w : ℕ → ℕ
  E : Fin 10 → ℕ
  G : Fin 10 → ℕ

namespace Plan

variable (p : Plan) (m : ℕ → Integers) (a : Fin 10 → ℕ)

/-- At each row take the larger shifted lower endpoint. -/
def low (L t : ℕ) (i : Fin 10) : ℕ :=
  max (L * p.v t * (m t).pe i + p.E i) (a i * (L * p.w t * (m t).pg i) + p.G i)

/-- The accumulated lower bound through row t. -/
def need (L : ℕ) : ℕ → Fin 10 → ℕ
  | 0, i => p.low m a L 0 i
  | t+1, i => max (p.low m a L (t+1) i) (need L t i)

/-- Check each observed feature, indexed by e, from row 0 through n. -/
def test {d : ℕ} (e : Fin d → Fin 10) (n L U : ℕ) : Bool :=
  (List.range (n+1)).all fun t =>
    decide (0 < p.v t) && decide (0 < p.w t) &&
      (List.finRange d).all fun j =>
        let i := e j
        let z := p.need m a L t i
        decide (0 < a i) && decide (0 < (m t).pe i) && decide (0 < (m t).pg i) &&
          decide (z ≤ U * p.v t * (m t).pe i + p.E i) &&
          decide (z ≤ a i * (U * p.w t * (m t).pg i) + p.G i)

/-- Read the integer parameters as choices in the real-valued test. -/
def choices {d : ℕ} (e : Fin d → Fin 10) (L : ℕ) : Choices (Fin d) :=
  ⟨fun t => (L : ℝ) * p.v t, fun t => (L : ℝ) * p.w t,
    fun _ j => (p.G (e j) : ℝ) - p.E (e j), fun _ => false⟩

def takeRows {d : ℕ} (e : Fin d → Fin 10) (t : ℕ) : Row (Fin d) :=
  ⟨fun j => (m t).read.pe (e j), fun j => (m t).read.pg (e j)⟩

def gains {d : ℕ} (e : Fin d → Fin 10) (j : Fin d) : ℝ := a (e j)

variable {d : ℕ} (e : Fin d → Fin 10)

private theorem low_eq (L t : ℕ) (i : Fin d) :
    (p.low m a L t (e i) : ℝ) =
      (p.choices e L).lower (gains a e) (takeRows m e) t i + p.E (e i) := by
  simp only [low, Nat.cast_max, Nat.cast_add, Nat.cast_mul, Choices.lower,
    choices, gains, takeRows, Integers.read, max_add]
  congr 1
  ring

private theorem need_eq (L t : ℕ) (i : Fin d) :
    (p.need m a L t (e i) : ℝ) =
      (p.choices e L).least (gains a e) (takeRows m e) t i + p.E (e i) := by
  induction t with
  | zero => exact p.low_eq m a e L 0 i
  | succ t ih =>
    rw [need, Nat.cast_max, low_eq, ih, max_add_add_right, Choices.least]
    simp [choices]

/-- Each upper endpoint checked in whole numbers gives a valid bound
on the least PE amount compatible with the real lower endpoints. -/
private theorem high {k : ℝ} {L U t : ℕ} {i : Fin d} (hk : k * L = U)
    (pe : p.need m a L t (e i) ≤ U * p.v t * (m t).pe (e i) + p.E (e i))
    (pg : p.need m a L t (e i) ≤ a (e i) * (U * p.w t * (m t).pg (e i)) + p.G (e i)) :
    (p.choices e L).least (gains a e) (takeRows m e) t i ≤
      (p.choices e L).upper k (gains a e) (takeRows m e) t i := by
  have pe' := (Nat.cast_le (α := ℝ)).mpr pe
  have pg' := (Nat.cast_le (α := ℝ)).mpr pg
  simp only [Nat.cast_add, Nat.cast_mul, need_eq p m a e] at pe' pg'
  rw [← hk] at pe' pg'
  apply le_min
  · change _ ≤ k * ((L : ℝ) * p.v t * (m t).pe (e i))
    linarith only [pe']
  · change _ ≤ k * ((a (e i) : ℝ) * ((L : ℝ) * p.w t * (m t).pg (e i))) +
        ((p.G (e i) : ℝ) - p.E (e i))
    linarith only [pg']

/-- A successful finite test is sufficient for the real-valued model.
All integers are checked by ordinary kernel reduction. -/
theorem valid {n L U : ℕ} {k : ℝ} (pos : 0 < L) (hk : k * L = U) (hk' : 1 ≤ k)
    (test : p.test m a e n L U = true) :
    Reduced n k (gains a e) (takeRows m e) := by
  simp only [Plan.test, List.all_eq_true, List.mem_range, List.mem_finRange,
    forall_const, Bool.and_eq_true, decide_eq_true_eq] at test
  have obs (t : ℕ) (ht : t ≤ n) := test t (Nat.lt_succ_of_le ht)
  apply Passes.reduced (c := p.choices e L) _ hk'
  · intro j
    exact Nat.cast_pos.mpr (((obs 0 (Nat.zero_le _)).2 j).1.1.1.1)
  · intro t ht j
    have data := ((obs t ht).2 j).1.1
    exact ⟨Nat.cast_pos.mpr data.1.2, Nat.cast_pos.mpr data.2⟩
  · constructor
    · intro t ht
      obtain ⟨⟨hv, hw⟩, h⟩ := obs t ht
      exact ⟨mul_pos (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr hv),
        mul_pos (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr hw),
        fun j => p.high m a e hk (h j).1.2 (h j).2⟩
    · intro t _ i
      simp [choices]

end Plan
end
end LipidPanel
