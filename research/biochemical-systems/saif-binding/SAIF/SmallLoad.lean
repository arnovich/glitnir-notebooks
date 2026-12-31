import SAIF.LoadOrder
import SAIF.Observations
import SAIF.Resolved
import SAIF.Threshold

/-! # The entire range from zero to 0.36

The two closed capacity intervals share an endpoint. They use the same
base conclusions. The interval nearer the threshold also checks the
sign of the slope and the curvature around its minimum.
-/

namespace SAIF
open Set Tube Tube.Strip

variable {τ L : ℝ} {X : ℝ → State}

theorem near_record (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Icc (33/100:ℝ) (36/100))
    (hX : LoadBounds τ L X) : Record (small ++ shape) τ L X := by
  apply narrow_checked (by linarith [hτ.1] : 0 ≤ τ) _ hX.run.right (waiting_at hτ hX).1
  norm_num [narrow, capacityUnit]
  exact ⟨hL.1, by linarith [hL.2]⟩

theorem small_record (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Icc (0:ℝ) (36/100))
    (hX : LoadBounds τ L X) : Record small τ L X := by
  rcases le_total L (33/100) with le | ge
  · apply broad_checked (by linarith [hτ.1] : 0 ≤ τ) _ hX.run.right (waiting_at hτ hX).1
    norm_num [broad, capacityUnit]
    exact ⟨hL.1, le⟩
  · exact (near_record hτ ⟨ge,hL.2⟩ hX).left

theorem small_early (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Icc (0:ℝ) (36/100))
    (hX : LoadBounds τ L X) : Early τ X := by
  have H := small_record hτ hL hX
  intro s hs
  have t : τ+s ∈ Icc τ 100 := ⟨by linarith [hs.1], by linarith [hs.2,hτ.2]⟩
  have u : τ+s-τ ∈ Icc (tick 0) (tick 900) := by
    norm_num [tick]
    exact hs
  have Y := H _ t ⟨0,900,.output,1760,1950⟩ (by decide) u
  have D := H _ t ⟨0,900,.difference,2400,3000⟩ (by decide) u
  have Z := H _ t ⟨0,900,.sensor,75,100⟩ (by decide) u
  norm_num [Strip.read, snapshot, coord, tick] at Y D Z
  norm_num
  exact ⟨⟨Y.1.le,Y.2.le⟩, ⟨Z.1.le,Z.2.le⟩, D.1.le⟩

theorem early_order (hτ : τ ∈ Icc (14:ℝ) 87) : EarlyOrder τ := by
  intro L M hL lt hM X Y hX hY
  exact load_order hτ hL lt hM hX hY (small_early hτ ⟨hL,lt.le.trans hM⟩ hX)
    (small_early hτ ⟨hL.trans lt.le,hM⟩ hY)

/-- Tight sensitivity bounds on the interval containing the near-threshold minima. -/
theorem short_order {M : ℝ} {Y : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hL : 0 ≤ L) (lt : L < M) (hM : M ≤ 36/100) (hX : LoadBounds τ L X)
    (hY : LoadBounds τ M Y) :
    ∀ s ∈ Icc (1/2:ℝ) (3/5),
      28/100*(M-L) ≤ X (τ+s) 1 - Y (τ+s) 1 ∧ X (τ+s) 1 - Y (τ+s) 1 ≤ 42/100*(M-L) :=
  load_order_short hτ hL lt hM hX hY (small_early hτ ⟨hL,lt.le.trans hM⟩ hX)
    (small_early hτ ⟨hL.trans lt.le,hM⟩ hY)

theorem small_window (hτ : τ ∈ Icc (14:ℝ) 87) : SmallWindow τ := by
  intro L hL X hX
  have H := small_record hτ hL hX
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    linarith [(small_early hτ hL hX s hs).1.2]
  · intro s hs
    have u := H.output (a := 0) (b := 250) (lo := 1800) (hi := 1950) (by decide)
      (t := τ+s) ⟨by linarith [hs.1], by linarith [hs.2,hτ.2]⟩
      (by norm_num [tick]; exact hs)
    norm_num [tick] at u
    exact u.1
  · intro t ht
    have u := H.output (a := 900) (b := 100000) (lo := 1800) (hi := 1950) (by decide)
      (t := t) ⟨by linarith [ht.1], ht.2⟩
      (by constructor <;> norm_num [tick] <;> linarith [ht.1,ht.2,hτ.1])
    norm_num [tick] at u
    exact ⟨u.1, by linarith [u.2]⟩

/-- A total-output check alone would miss the first free-output deficit. -/
theorem total_small (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Icc (0:ℝ) (36/100))
    (hX : LoadBounds τ L X) :
    ∀ t ∈ Icc τ 100, X t 1 + X t 4 ∈ Ioo (19/10:ℝ) (11/5) := by
  intro t ht
  have u := (small_record hτ hL hX).total (a := 0) (b := 100000)
    (lo := 1900) (hi := 2200) (by decide) ht
    (by constructor <;> norm_num [tick] <;> linarith [ht.1, ht.2, hτ.1])
  norm_num [tick] at u
  exact u

end SAIF
