import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LipidPanel.Model

/-! # Eliminate a feature gain by comparing two increments

Over a gap the two corrected amounts have the same nonnegative increase.
Each class supplies an interval for this increase. Comparing a lower and
an upper endpoint from two gaps removes the feature response. The result
is linear in products of PE and PG scales. The gaps may come from
different experiments if the feature responses are the same.
-/

namespace LipidPanel.Dual
noncomputable section

variable {ι : Type*} {n : ℕ} {k : ℝ} {α : ι → ℝ}
variable {m : ℕ → Row ι} {a b c d : Row ι} {p q r s u v w z : ℝ}

/-- The scales on the earlier row are p,q and on the later row r,s.
The first two inequalities say both upper endpoints are nonnegative.
The last two say each lower endpoint is below the opposite upper one. -/
structure Gap (k : ℝ) (α : ι → ℝ) (a b : Row ι) (p q r s : ℝ) : Prop where
  pe : ∀ i, p * a.pe i ≤ k * (r * b.pe i)
  pg : ∀ i, q * a.pg i ≤ k * (s * b.pg i)
  lower : ∀ i, r * b.pe i - k * (p * a.pe i) ≤ α i * (k * (s * b.pg i) - q * a.pg i)
  upper : ∀ i, α i * (s * b.pg i - k * (q * a.pg i)) ≤ k * (r * b.pe i) - p * a.pe i

/-- Two lower endpoints can be multiplied if either is nonnegative.
If both were negative, their product alone would give no useful bound. -/
theorem Gap.cross (g : Gap k α a b p q r s) (h : Gap k α c d u v w z)
    (i : ι)
    (sign : k * (p * a.pe i) ≤ r * b.pe i ∨ k * (v * c.pg i) ≤ z * d.pg i) :
    (r * b.pe i - k * (p * a.pe i)) * (z * d.pg i - k * (v * c.pg i)) ≤
      (k * (s * b.pg i) - q * a.pg i) * (k * (w * d.pe i) - u * c.pe i) := by
  have pos := sub_nonneg.mpr (g.pg i)
  rcases le_total (k * (v * c.pg i)) (z * d.pg i) with up | down
  · have f := mul_le_mul_of_nonneg_right (g.lower i) (sub_nonneg.mpr up)
    exact f.trans (by
      rw [mul_comm (α i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.upper i) pos)
  · rcases sign with left | right
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr left) (sub_nonpos.mpr down)).trans
        (mul_nonneg pos (sub_nonneg.mpr (h.pe i)))
    · rw [le_antisymm down right, sub_self, mul_zero]
      exact mul_nonneg pos (sub_nonneg.mpr (h.pe i))

private def Box (k : ℝ) (α : ι → ℝ) (a : Row ι) (p q : ℝ) (x : Row ι) : Prop :=
  ∀ i, (p * a.pe i ≤ x.pe i ∧ x.pe i ≤ k * (p * a.pe i)) ∧
    (α i * (q * a.pg i) ≤ x.pg i ∧ x.pg i ≤ k * (α i * (q * a.pg i)))

private def Increase (x y : Row ι) : Prop :=
  ∀ i, x.pe i ≤ y.pe i ∧ y.pe i - x.pe i = y.pg i - x.pg i

private theorem combine {x y : Row ι} (hα : ∀ i, 0 < α i)
    (first : Box k α a p q x) (last : Box k α b r s y) (step : Increase x y) :
    Gap k α a b p q r s := by
  constructor
  · intro i
    exact (first i).1.1.trans ((step i).1.trans (last i).1.2)
  · intro i
    apply (mul_le_mul_iff_right₀ (hα i)).mp
    linarith only [(first i).2.1, (last i).2.2, (step i).1, (step i).2]
  · intro i
    linarith only [(first i).1.2, (last i).1.1, (first i).2.1, (last i).2.2, (step i).2]
  · intro i
    linarith only [(first i).1.1, (last i).1.2, (first i).2.2, (last i).2.1, (step i).2]

private theorem span {x : ℕ → Row ι} (step : ∀ i, i < n → AddOrReset (x i) (x (i+1)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : AddOrReset (x i) (x j) := by
  induction j, hij using Nat.le_induction with
  | base => exact Or.inl (fun _ => ⟨le_rfl, by simp⟩)
  | succ j _ ih =>
    rcases step j hj with next | reset
    · rcases ih (Nat.le_of_succ_le hj) with prior | reset
      · exact Or.inl fun l => ⟨(prior l).1.trans (next l).1,
          by linarith only [(prior l).2, (next l).2]⟩
      · exact Or.inr fun l => by linarith only [reset l, (next l).2]
    · exact Or.inr reset

/-- A prefix ending at t admits nonnegative scales, strictly positive
on row t. If its terminal classes coincide, replace every earlier row
by zero in this necessary test. This covers complete resets without
dividing by a survival fraction. The last identity preserves relative
scales at a row common to two prefixes. -/
theorem prefixes (fit : Reduced n k α m) :
    ∃ V W : ℕ → ℕ → ℝ,
      (∀ t ≤ n, 0 < V t t ∧ 0 < W t t ∧
        (∀ i ≤ t, 0 ≤ V t i ∧ 0 ≤ W t i) ∧
        ∀ i j, i < j → j ≤ t → Gap k α (m i) (m j) (V t i) (W t i) (V t j) (W t j)) ∧
      ∀ t u i, V t i * W u i = V u i * W t i := by
  classical
  obtain ⟨_, hα, x, read, step⟩ := fit
  choose! v w hv hw bounds using fun i hi => (read i hi).2
  let erase (t i : ℕ) := (∀ l, (x t).pe l = (x t).pg l) ∧ i ≠ t
  let pad (a : ℕ → ℝ) (t i : ℕ) := if erase t i then 0 else a i
  refine ⟨pad v, pad w, ?_, ?_⟩
  · intro t ht
    have keep : ¬ erase t t := fun h => h.2 rfl
    refine ⟨by simpa only [pad, ite_eq_right keep] using hv t ht,
      by simpa only [pad, ite_eq_right keep] using hw t ht, ?_, ?_⟩
    · intro i hi
      by_cases h : erase t i
      · simp [pad, h]
      · simpa only [pad, ite_eq_right h] using ⟨(hv i (hi.trans ht)).le, (hw i (hi.trans ht)).le⟩
    · intro i j ij jt
      have jn := jt.trans ht
      have box : Box k α (m j) (v j) (w j) (x j) := bounds j jn
      by_cases eq : ∀ l, (x t).pe l = (x t).pg l
      · have first : erase t i := ⟨eq, (ij.trans_le jt).ne⟩
        let zero : Row ι := ⟨fun _ => 0, fun _ => 0⟩
        have empty (a : Row ι) : Box k α a 0 0 zero := by simp [Box, zero]
        simp only [pad, ite_eq_left first]
        rcases jt.eq_or_lt with h | h
        · subst j
          rw [ite_eq_right keep, ite_eq_right keep]
          exact combine hα (empty _) box (fun l => ⟨(read t ht).1 l |>.1.le,
            by simp only [zero, sub_zero, eq l]⟩)
        · have last : erase t j := ⟨eq, h.ne⟩
          rw [ite_eq_left last, ite_eq_left last]
          exact combine hα (empty _) (empty _) (fun _ => ⟨le_rfl, rfl⟩)
      · simp only [pad, erase, eq, false_and, ite_false]
        apply combine hα (x := x i) (bounds i (ij.le.trans jn)) box
        rcases span step ij.le jn with good | equal
        · exact good
        · rcases span step jt ht with after | final
          · exact (eq fun l => by linarith only [equal l, (after l).2]).elim
          · exact (eq final).elim
  · intro t u i
    unfold pad
    split_ifs <;> simp

end
end LipidPanel.Dual
