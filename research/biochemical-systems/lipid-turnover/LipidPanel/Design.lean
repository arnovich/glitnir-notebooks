import LipidPanel.Integer

/-! # Constructing two fits with common feature responses

A design fixes one integer vector of gains and two independent sets
of scale and offset choices. The gain vector has ten entries even
when some columns are omitted. Only the selected entries are used.
-/

namespace LipidPanel
noncomputable section

def entry (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

def columns (l : List ℕ) (i : Fin 10) : ℕ := entry l i.val

structure Design where
  gain : Fin 10 → ℕ
  first : Plan
  second : Plan

def Design.check (s : Design) {d : ℕ} (e : Fin d → Fin 10) (n r L U : ℕ)
    (x y : ℕ → Integers) : Bool :=
  s.first.test x s.gain e n L U && s.second.test y s.gain e r L U

theorem Design.valid (s : Design) {d : ℕ} {e : Fin d → Fin 10} {n r L U : ℕ}
    {x y : ℕ → Integers} {k : ℝ} (pos : 0 < L) (hk : k * L = U) (hk' : 1 ≤ k)
    (pass : s.check e n r L U x y = true) :
    Reduced n k (Plan.gains s.gain e) (Plan.takeRows x e) ∧
    Reduced r k (Plan.gains s.gain e) (Plan.takeRows y e) := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp pass
  exact ⟨s.first.valid x s.gain e pos hk hk' a, s.second.valid y s.gain e pos hk hk' b⟩

end
end LipidPanel
