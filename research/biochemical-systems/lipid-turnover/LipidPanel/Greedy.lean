import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import LipidPanel.Model

/-! # Eliminating the unknown profiles

At fixed gains and row scales, a single offset per feature relates PE
and PG. On any interval without complete replacement, the corrected
PE amount is nondecreasing. To obtain the smallest possible amount,
take the larger of the current lower bound and the previous amount.
A complete replacement sets the offset to zero and starts a fresh interval.
-/

namespace LipidPanel
noncomputable section

/-- Two row scales v,w, an offset d, and a reset flag on the
transition from row t to t+1. -/
structure Choices (ι : Type*) where
  v : ℕ → ℝ
  w : ℕ → ℝ
  d : ℕ → ι → ℝ
  reset : ℕ → Bool

variable {ι : Type*} {n : ℕ} {k : ℝ} {α : ι → ℝ} {m : ℕ → Row ι}

def Choices.lower (c : Choices ι) (α : ι → ℝ) (m : ℕ → Row ι)
    (t : ℕ) (i : ι) : ℝ :=
  max (c.v t * (m t).pe i) (α i * (c.w t * (m t).pg i) + c.d t i)

def Choices.upper (c : Choices ι) (k : ℝ) (α : ι → ℝ) (m : ℕ → Row ι)
    (t : ℕ) (i : ι) : ℝ :=
  min (k * (c.v t * (m t).pe i)) (k * (α i * (c.w t * (m t).pg i)) + c.d t i)

/-- The least possible PE amount respecting all lower bounds so far. -/
def Choices.least (c : Choices ι) (α : ι → ℝ) (m : ℕ → Row ι) : ℕ → ι → ℝ
  | 0, i => c.lower α m 0 i
  | t+1, i => if c.reset t then c.lower α m (t+1) i else
      max (c.lower α m (t+1) i) (c.least α m t i)

/-- A finite test for fixed nuisance parameters. -/
def Passes (n : ℕ) (k : ℝ) (α : ι → ℝ) (m : ℕ → Row ι) (c : Choices ι) : Prop :=
  (∀ t, t ≤ n → 0 < c.v t ∧ 0 < c.w t ∧
    ∀ i, c.least α m t i ≤ c.upper k α m t i) ∧
  (∀ t, t < n → ∀ i, c.d (t+1) i = if c.reset t then 0 else c.d t i)

variable {c : Choices ι}

private theorem lower_le (t : ℕ) (i : ι) :
    c.lower α m t i ≤ c.least α m t i := by
  cases t with
  | zero => exact le_rfl
  | succ t =>
    rw [Choices.least]
    split
    · exact le_rfl
    · exact le_max_left _ _

/-- Passing the test constructs a valid reduced trajectory. -/
theorem Passes.reduced (pass : Passes n k α m c) (hk : 1 ≤ k)
    (hc : ∀ i, 0 < α i) (hm : ∀ t, t ≤ n → Positive (m t)) :
    Reduced n k α m := by
  let x (t : ℕ) : Row ι := ⟨c.least α m t, fun i => c.least α m t i - c.d t i⟩
  refine ⟨hk, hc, x, ?_, ?_⟩
  · intro t ht
    obtain ⟨hv, hw, h⟩ := pass.1 t ht
    have pe (i : ι) := (le_max_left _ _).trans (lower_le (c := c) (α := α) (m := m) t i)
    have pg (i : ι) := le_sub_iff_add_le.mpr
      ((le_max_right _ _).trans (lower_le (c := c) (α := α) (m := m) t i))
    refine ⟨fun i => ⟨(mul_pos hv (hm t ht i).1).trans_le (pe i),
      (mul_pos (hc i) (mul_pos hw (hm t ht i).2)).trans_le (pg i)⟩, c.v t, c.w t, hv, hw, ?_⟩
    intro i
    exact ⟨⟨pe i, (h i).trans (min_le_left _ _)⟩,
      ⟨pg i, sub_le_iff_le_add.mpr ((h i).trans (min_le_right _ _))⟩⟩
  · intro t ht
    by_cases h : c.reset t = true
    · right
      intro i
      have diff := pass.2 t ht i
      simp only [x, h, ↓reduceIte] at diff ⊢
      rw [diff, sub_zero]
    · left
      intro i
      have diff := pass.2 t ht i
      rw [ite_eq_right h] at diff
      change c.least α m t i ≤ c.least α m (t+1) i ∧ _
      constructor
      · rw [Choices.least, ite_eq_right h]
        exact le_max_right _ _
      · simp only [x, diff]
        ring

/-- If the model has a solution, its scales and offsets pass the test.
In particular no assumption that survival is strictly positive is needed. -/
theorem Reduced.passes (h : Reduced n k α m) : ∃ c, Passes n k α m c := by
  classical
  obtain ⟨_, _, x, seen, step⟩ := h
  have scales (t : ℕ) : ∃ v w : ℝ, t ≤ n → 0 < v ∧ 0 < w ∧ ∀ i,
      (v * (m t).pe i ≤ (x t).pe i ∧ (x t).pe i ≤ k * (v * (m t).pe i)) ∧
      (α i * (w * (m t).pg i) ≤ (x t).pg i ∧
        (x t).pg i ≤ k * (α i * (w * (m t).pg i))) := by
    by_cases ht : t ≤ n
    · obtain ⟨v, w, data⟩ := (seen t ht).2
      exact ⟨v, w, fun _ => data⟩
    · exact ⟨1, 1, fun h => (ht h).elim⟩
  choose v w obs using scales
  let c : Choices ι := ⟨v, w, fun t i => (x t).pe i - (x t).pg i,
    fun t => decide (∀ i, (x (t+1)).pe i = (x (t+1)).pg i)⟩
  have lo (t : ℕ) (ht : t ≤ n) (i : ι) : c.lower α m t i ≤ (x t).pe i := by
    obtain ⟨pe, pg⟩ := (obs t ht).2.2 i
    exact max_le pe.1 (by simp only [c]; linarith only [pg.1])
  have le (t : ℕ) (ht : t ≤ n) (i : ι) : c.least α m t i ≤ (x t).pe i := by
    induction t with
    | zero => exact lo 0 ht i
    | succ t ih =>
      rw [Choices.least]
      split
      · exact lo (t+1) ht i
      · rename_i h
        have no : ¬ ∀ i, (x (t+1)).pe i = (x (t+1)).pg i := by
          simpa only [c, decide_eq_true_eq] using h
        exact max_le (lo _ ht i)
          ((ih (Nat.le_of_succ_le ht)).trans (((step t ht).resolve_right no) i).1)

  refine ⟨c, ?_, ?_⟩
  · intro t ht
    obtain ⟨hv, hw, h⟩ := obs t ht
    refine ⟨hv, hw, fun i => (le t ht i).trans ?_⟩
    exact le_min (h i).1.2 (by simp only [c]; linarith only [(h i).2.2])
  · intro t ht i
    simp only [c, decide_eq_true_eq]
    split
    · rename_i h
      rw [h i, sub_self]
    · rename_i h
      linarith only [(((step t ht).resolve_right h) i).2]

theorem reduced_iff (hk : 1 ≤ k) (hc : ∀ i, 0 < α i)
    (hm : ∀ t, t ≤ n → Positive (m t)) :
    Reduced n k α m ↔ ∃ c, Passes n k α m c :=
  ⟨Reduced.passes, fun ⟨_, pass⟩ => pass.reduced hk hc hm⟩

end
end LipidPanel
