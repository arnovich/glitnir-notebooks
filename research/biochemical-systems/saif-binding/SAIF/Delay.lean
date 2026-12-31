import SAIF.DecayCone
import SAIF.DelayOrder
import SAIF.SharpStartup
import SAIF.SmallLoad

/-! # Waiting changes the response at fixed elapsed time

Before the earlier switch both trajectories satisfy the same unloaded
equations. Compare two points of the later unloaded path, then use that
initial ordering on the two loaded paths. The two time arguments in the
conclusion differ by exactly the difference of the switch times.
-/

namespace SAIF
open Set

noncomputable def imbalance (p : State) : ℝ := p 2 - p 3

variable {τ σ L M : ℝ} {X Y : ℝ → State}

theorem shared_wait (hτ : τ ∈ Icc (14:ℝ) 87) (h : τ ≤ σ)
    (hx : LoadBounds τ L X) (hy : LoadBounds σ M Y) : X τ = Y τ := by
  have sub : Icc (0:ℝ) τ ⊆ Icc (0:ℝ) σ := Icc_subset_Icc le_rfl h
  have cut : solves 0 0 τ Y := fun t ht => (hy.run.left t (sub ht)).mono sub
  exact phase_unique hx.run.left cut (hx.run.start.trans hy.run.start.symm)
    (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (hx.before t ht 3).1)
    (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (hy.before t (sub ht) 3).1)
    (field_lip 0) (right_mem_Icc.mpr (by linarith [hτ.1]))

theorem delay_response (hτ : τ ∈ Icc (14:ℝ) 87) (hσ : σ ∈ Icc (14:ℝ) 87)
    (h : τ < σ) (hL : L ∈ Icc (0:ℝ) (36/100))
    (hx : LoadBounds τ L X) (hy : LoadBounds σ L Y) :
    let d := imbalance (X τ) - imbalance (Y σ)
    0 < d ∧ ∀ s ∈ Icc (0:ℝ) (9/10), 1/10*d ≤ X (τ+s) 1 - Y (σ+s) 1 ∧
      X (τ+s) 1 - Y (σ+s) 1 ≤ 55/100*d := by
  have start : WaitingOrder (X τ) (Y σ) := by
    rw [shared_wait hτ h.le hx hy]
    exact waiting_order hy.run.left (decay_region hσ hy) (decay_start hσ hy) hτ.1 h le_rfl
  exact ⟨start.1, delay_order hτ hσ hL.2 hx hy (small_early hτ hL hx)
    (small_early hσ hL hy) start⟩

theorem earlier_higher (hτ : τ ∈ Icc (14:ℝ) 87) (hσ : σ ∈ Icc (14:ℝ) 87)
    (h : τ < σ) (hL : L ∈ Icc (0:ℝ) (36/100))
    (hx : LoadBounds τ L X) (hy : LoadBounds σ L Y) (s : ℝ) (hs : s ∈ Icc (0:ℝ) (9/10)) :
    Y (σ+s) 1 < X (τ+s) 1 := by
  obtain ⟨pos, cmp⟩ := delay_response hτ hσ h hL hx hy
  linarith only [pos, (cmp s hs).1]

end SAIF
