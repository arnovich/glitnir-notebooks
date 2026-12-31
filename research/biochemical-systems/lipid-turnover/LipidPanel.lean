import LipidPanel.Example
import LipidPanel.Identification
import LipidPanel.Mixed

/-! # What the matched diacyl signals can separate

A shared retention fraction is more restrictive than sharing only the
incoming composition. The comparisons use identical observations,
allowances and freedom in the measurement scales.
-/

namespace LipidPanel
noncomputable section

/-- On all ten features each condition fits with its own single
calibration, but no one calibration works for the six series together. -/
theorem one_calibration :
    Pair 5 5 palmA palmB 0.077 ∧ Pair 6 4 oleA oleB 0.077 ∧
    Pair 6 6 cisA cisB 0.077 ∧ ¬ Joint id 0.077 := by
  obtain ⟨a, b, x, y⟩ := palmitate.2
  obtain ⟨u, v, p, q⟩ := cisvaccenate.2
  exact ⟨⟨a, b, x.weaken (by norm_num) (by norm_num), y.weaken (by norm_num) (by norm_num)⟩,
    palmitoylate.2,
    ⟨u, v, p.weaken (by norm_num) (by norm_num), q.weaken (by norm_num) (by norm_num)⟩,
    joint.1 _ (by norm_num)⟩

/-- The measured signals separate two assumptions at the same tolerance. -/
def Separates {d : ℕ} (e : Fin d → Fin 10) (ε : ℝ) : Prop :=
  (¬ Joint e ε) ∧ Alternative.Six e (factor ε)

/-- The complete set of 760 matched diacyl signals. -/
theorem all_signals : Separates id 0.0875 :=
  ⟨joint.1 _ (by norm_num), Alternative.all_fit⟩

/-- The 684 signals after dropping the lowest-share PG feature. -/
theorem nine_signals : Separates Contrast.omit 0.0484 :=
  ⟨joint_nine.1 _ (by norm_num), Alternative.nine_fit⟩

/-- The 380 signals on the five named features. -/
theorem five_signals : Separates Contrast.five 0.023 :=
  ⟨joint_five.1 _ (by norm_num), Alternative.five_fit⟩

/-- A separation within the two cis-vaccenate series alone. -/
theorem cis_signals :
    (¬ Pair 6 6 cisA cisB 0.0478) ∧
    ∃ a b, FlexFits 6 (factor 0.0478) a b cisA ∧ FlexFits 6 (factor 0.0478) a b cisB := by
  obtain ⟨α, A, B⟩ := Alternative.cis_reduced
  exact ⟨cisvaccenate.1 _ (by norm_num), α, fun _ => 1,
    Alternative.realize A, Alternative.realize B⟩

/-- With 5 percent on nine features, common retention fails for any
allowance on the tenth. Independent retention fits even with 15 percent
on that tenth feature in both classes. -/
theorem uneven_signals :
    (∀ δ, ¬ CommonErrors 0.05 δ) ∧ SeparateErrors 0.05 0.15 :=
  ⟨weak_channel (by norm_num) (by norm_num), Alternative.soft_fit⟩

end
end LipidPanel
