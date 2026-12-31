import SilentMove.Dynamics

/-! # The zero-residual condition is a pair of Fourier moments -/
noncomputable section
namespace SilentMove
open Real Set

def C (u : ℝ → ℝ) (j : ℕ) := cInt u j turn
def S (u : ℝ → ℝ) (j : ℕ) := sInt u j turn

theorem readings {u x y : ℝ → ℝ} (hu : IntegrableSpeed u) {j : ℕ}
    (h : Solution u j x y) : x turn = C u j ∧ y turn = -S u j := by
  obtain ⟨hx,hy⟩ := unique h (solve hu j)
  rw [hx right_mem_uIcc,hy right_mem_uIcc]
  have hs : sin ((j:ℝ)*(2*π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 j
  simp [position,velocity,C,S,turn,cos_nat_mul_two_pi,hs]

theorem quiet_iff {n : ℕ} {u : ℝ → ℝ} (hu : IntegrableSpeed u) :
    Quiet n u ↔ ∀ j : ℕ, 0 < j → j < n → C u j = 0 ∧ S u j = 0 := by
  constructor
  · intro h j hj hn
    obtain ⟨x,y,hxy,_⟩ := well_posed hu j
    have := h j hj hn _ _ hxy
    rw [(readings hu hxy).1, (readings hu hxy).2, neg_eq_zero] at this
    exact this
  · intro h j hj hn x y hxy
    rw [(readings hu hxy).1, (readings hu hxy).2, neg_eq_zero]
    exact h j hj hn

end SilentMove
