import SAIF.SharpPath

/-! # Waiting for the load

The region reached at time 14 fits into a single stationary box. The
stopping time can be any real number in the specified interval.
-/

namespace SAIF
open Set Tube

theorem Tube.waitFixed :
    test false (load false) (milli 100000) (milli 1920) (milli 1930)
      (arcs (load false) (milli 100000) false waiting.center waiting.center)
      waiting.radius waiting.radius = true := by
  decide +kernel

theorem entry_waits {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hX : LoadBounds τ L X) : waiting.holds false (coord (X 14)) := by
  have H : joins false false Sharp.entry.center Sharp.entry.radius
      waiting.center waiting.radius = true := by decide +kernel
  exact joins_sound H (Sharp.at_fourteen hτ hX)

theorem waiting_at {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hX : LoadBounds τ L X) : waiting.holds false (coord (X τ)) ∧ X τ 4 = 0 := by
  have stay := hold (q := waiting) waitFixed hX.run.left (by norm_num : (0:ℝ) ≤ 14)
    (by linarith [hτ.2]) (entry_waits hτ hX)
  have occ := hX.before τ ⟨by linarith [hτ.1],le_rfl⟩ 4
  exact ⟨(stay τ ⟨hτ.1,le_rfl⟩).2, le_antisymm occ.2 occ.1⟩

end SAIF
