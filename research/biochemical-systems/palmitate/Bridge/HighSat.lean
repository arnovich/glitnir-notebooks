module

public import Bridge.HighGeometry

/-!
For the saturated bound we can use the uniform cost 808 at first. The
decreasing cost gives the better estimate later. Its denominator is
positive, so multiplying both gap and half-saturation term by that
denominator preserves the strict comparison.
-/

@[expose] public section
noncomputable section
namespace Bridge

def upperSGap (t : ℝ) :=
  (t-highS t-20)*(1-fraction t) - 2.251*(remaining t+20*fraction t)

theorem upper_s_clear {t : ℝ} (hf : 0 < 1-fraction t) :
    (t-highS t-lateS t)*(1-fraction t) = upperSGap t := by
  unfold upperSGap lateS
  field_simp
  ring

theorem upper_s_cancel {t w : ℝ} (hf : 0 < 1-fraction t)
    (h : 0 < demandMargin w (highDs t) 3.499 (17.52*(1-fraction t)) (upperSGap t)) :
    0 < demandMargin w (highDs t) 3.499 17.52 (t-highS t-lateS t) := by
  rw [← upper_s_clear hf] at h
  apply pos_of_mul_pos_left _ hf.le
  unfold demandMargin at h ⊢
  linarith only [h]

set_option maxHeartbeats 14000000 in
theorem upper_s_fixed {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2308) :
    0 ≤ t-highS t-808 ∧
    0 < demandMargin (highW t) (highDs t) 3.499 17.52 (t-highS t-808) ∧
    0 < demandMargin t (highDs t) 3.499 17.52 (t-highS t-808) := by
  have hr : (2000 ≤ t ∧ t ≤ 2100) ∨ (2100 ≤ t ∧ t ≤ 2308) :=
    (le_total t 2100).imp (And.intro hl) (fun h => ⟨h, hu⟩)
  rcases hr with ⟨lo, hi⟩ | ⟨lo, hi⟩
  all_goals
    refine over_interval (fun x =>
      0 ≤ x-highS x-808 ∧
      0 < demandMargin (highW x) (highDs x) 3.499 17.52 (x-highS x-808) ∧
      0 < demandMargin x (highDs x) 3.499 17.52 (x-highS x-808))
      (by norm_num [demandMargin, highW, highDs, highS, highU, scale]) ?_ lo hi
    intro y hy
    unfold demandMargin highW highDs highS highU scale
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> positivity

set_option maxHeartbeats 21000000 in
theorem upper_s_scaled {t : ℝ} (hl : 2308 ≤ t) (hu : t ≤ 2740) :
    0 ≤ upperSGap t ∧
    0 < demandMargin (highW t) (highDs t) 3.499 (17.52*(1-fraction t)) (upperSGap t) ∧
    0 < demandMargin t (highDs t) 3.499 (17.52*(1-fraction t)) (upperSGap t) := by
  have hr : (2308 ≤ t ∧ t ≤ 2550) ∨ (2550 ≤ t ∧ t ≤ 2700) ∨
      (2700 ≤ t ∧ t ≤ 2740) := by
    rcases le_total t 2550 with h | h
    · exact Or.inl ⟨hl, h⟩
    exact Or.inr ((le_total t 2700).imp (And.intro h) (fun k => ⟨k, hu⟩))
  rcases hr with ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
  all_goals
    refine over_interval (fun x =>
      0 ≤ upperSGap x ∧
      0 < demandMargin (highW x) (highDs x) 3.499 (17.52*(1-fraction x)) (upperSGap x) ∧
      0 < demandMargin x (highDs x) 3.499 (17.52*(1-fraction x)) (upperSGap x))
      (by norm_num [demandMargin, upperSGap, highW, highDs, highS, highU,
        fraction, remaining, scale]) ?_ lo hi
    intro y hy
    unfold demandMargin upperSGap highW highDs highS highU fraction remaining scale
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> positivity

end Bridge
