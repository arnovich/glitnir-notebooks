module

public import Bridge.HighGeometry

/-! Unsaturated-chain service in the upper inventory range. -/

@[expose] public section
noncomputable section
namespace Bridge

def upperUGap (t : ℝ) := gapU t (highS t) (highU t) (lateU t)

set_option maxHeartbeats 6500000 in
theorem upper_u_total {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2740) :
    0 ≤ upperUGap t ∧ 0 < demandMargin t (highDu t) 2.799 23.34 (upperUGap t) := by
  have hr : (2000 ≤ t ∧ t ≤ 2400) ∨ (2400 ≤ t ∧ t ≤ 2740) :=
    (le_total t 2400).imp (And.intro hl) (fun h => ⟨h, hu⟩)
  rcases hr with ⟨lo, hi⟩ | ⟨lo, hi⟩
  all_goals
    refine over_interval (fun x =>
      0 ≤ upperUGap x ∧ 0 < demandMargin x (highDu x) 2.799 23.34 (upperUGap x))
      (by norm_num [demandMargin, upperUGap, gapU, lateU, remaining, highDu,
        highS, highU, scale]) ?_ lo hi
    intro y hy
    unfold demandMargin upperUGap gapU lateU remaining highDu highS highU scale
    constructor <;> field_simp <;> ring_nf <;> positivity

def upperUMargin (t : ℝ) :=
  demandMargin (highW t) (highDu t) 2.799 23.34 (upperUGap t)

set_option maxHeartbeats 15000000 in
theorem upper_u_stock {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2740) :
    0 < upperUMargin t := by
  have hr : (2000 ≤ t ∧ t ≤ 2250) ∨ (2250 ≤ t ∧ t ≤ 2600) ∨
      (2600 ≤ t ∧ t ≤ 2740) := by
    rcases le_total t 2250 with h | h
    · exact Or.inl ⟨hl, h⟩
    exact Or.inr ((le_total t 2600).imp (And.intro h) (fun k => ⟨k, hu⟩))
  rcases hr with ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
  all_goals
    refine over_interval (fun x => 0 < upperUMargin x)
      (by norm_num [upperUMargin, demandMargin, upperUGap, gapU, lateU, remaining,
        highW, highDu, highS, highU, scale]) ?_ lo hi
    intro y hy
    unfold upperUMargin demandMargin upperUGap gapU lateU remaining highW highDu highS highU scale
    field_simp
    ring_nf
    positivity

end Bridge
