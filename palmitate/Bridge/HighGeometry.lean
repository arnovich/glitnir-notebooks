module

public import Bridge.Profiles

/-!
For the upper range of combined inventory we use two degree-seven curves with
positive slopes. Removing the feedback denominator makes every service
test a polynomial estimate, including the two different cost bounds.
-/

@[expose] public section
noncomputable section
namespace Bridge

def demandMargin (w d J K y : ℝ) :=
  J*y*(1+w/1200) - (d*4.4881 + (0.0006-0.0005999*d)*w*(1+w/1200))*(K+y)

theorem demandMargin_pos {w d J K y : ℝ} (hw : 0 ≤ w) (h : 0 < demandMargin w d J K y) :
    demand w d * (K+y) < J*y := by
  have hp : 0 < 1+w/1200 := by positivity
  have hd : demand w d * (1+w/1200) =
      d*4.4881 + (0.0006-0.0005999*d)*w*(1+w/1200) := by
    unfold demand fastB
    rw [add_mul, mul_assoc d, div_mul_cancel₀ _ hp.ne']
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [mul_right_comm, hd]
  exact sub_pos.mp h

/-- A nonnegative service gap may be enlarged once the strict estimate
holds. In particular either upper bound on the cost suffices. -/
theorem demandMargin_extend {w d J K y Y : ℝ} (hw : 0 ≤ w)
    (hj : 0 < J) (hk : 0 < K) (hy : 0 ≤ y) (hle : y ≤ Y)
    (hm : 0 < demandMargin w d J K y) : demand w d * (K+Y) < J*Y := by
  have h := demandMargin_pos hw hm
  have hd : demand w d ≤ J := by
    apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hk hy)
    linarith only [h, mul_pos hj hk]
  linarith only [h, mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hle)]

set_option maxHeartbeats 5000000 in
theorem high_geometry {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2740) :
    highS t ≤ highU t ∧ 0 ≤ highW t ∧ 0 ≤ highDs t ∧ 0 ≤ highDu t := by
  have hr : (2000 ≤ t ∧ t ≤ 2400) ∨ (2400 ≤ t ∧ t ≤ 2740) :=
    (le_total t 2400).imp (And.intro hl) (fun h => ⟨h, hu⟩)
  rcases hr with ⟨lo, hi⟩ | ⟨lo, hi⟩
  all_goals
    refine over_interval (fun x =>
      highS x ≤ highU x ∧ 0 ≤ highW x ∧ 0 ≤ highDs x ∧ 0 ≤ highDu x)
      (by norm_num [highW, highS, highU, highDs, highDu, scale]) ?_ lo hi
    intro y hy
    unfold highW highS highU highDs highDu scale
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

end Bridge
