import OneBitLimits.Cases
import OneBitLimits.Error

/-! # Necessary error radii for uniform tracking

Only the known plant, initial state and possible step are used to choose
the schedules, sampling time and binary decision. The result uses one
admissible saturated instance, even when the time can depend on that data.
-/

namespace OneBitLimits
open MissingBit Set
noncomputable section

variable {T δ s : ℝ}

abbrev NoiseCase (T δ s : ℝ) :=
  Feasible (instancePlant true) startState (1881 / 2000) 2 T δ s

theorem noise_curve (hs : s ≤ 4) (hδ : 0 ≤ δ) (h : NoiseCase T δ s) (ht : T ≤ 4) :
    2 < T ∧ 2 * δ < errorEnvelope T := by
  obtain ⟨P, f, hr⟩ := h
  have he := P.after_switch hs (by norm_num) hδ hr
  have b := hard_gap_curve rfl rfl rfl rfl rfl rfl rfl rfl P.init rfl (P.sched false)
    (P.sol false false) (P.sol true false) T ⟨P.time.1, ht⟩
  rw [ite_eq_right (not_lt.mpr he.le)] at b
  exact ⟨he, (P.separated hs (by norm_num) hr).trans_le b⟩

theorem noise_case_four (hδ : 0 ≤ δ) (h : NoiseCase T δ 4) :
    δ < 739 / 2000 := by
  obtain ⟨P, f, hr⟩ := h
  have sep := P.separated (by norm_num) (by norm_num) hr
  by_cases ht : T ≤ 4
  · let i := f (P.reading false)
    let j := f (P.reading true)
    have agree : P.x true j T 3 = P.x true i T 3 := by rw [P.observation, P.observation]
    have bound := hard_gap_track_four rfl rfl rfl rfl rfl rfl rfl rfl P.init rfl (P.sched i)
      (P.sol false i) (P.sol true i) (P.sched j) (P.sol true j) agree ⟨P.time.1, ht⟩
      (P.selected hδ hr (by norm_num) false).2 (P.selected hδ hr (by norm_num) true).1
    rw [P.observation, P.observation] at bound
    unfold Trial.gap at sep
    linarith
  · linarith [P.in_band hδ hr ⟨(not_le.mp ht).le, P.time.2⟩]

theorem noise_limit (hδ : 0 ≤ δ) (h : AdaptiveTime δ 4) : δ < 739 / 2000 := by
  obtain ⟨t, ht⟩ := h (instancePlant true) startState start_admitted (1881 / 2000)
    (by norm_num) 2 (by norm_num)
  exact noise_case_four hδ ht

theorem noise_case_three (hδ : 0 ≤ δ) (h : NoiseCase T δ 3) :
    δ < 303 / 1000 := by
  obtain ⟨P, f, hr⟩ := h
  have sep := P.separated (by norm_num) (by norm_num) hr
  by_cases ht : T ≤ 3
  · let i := f (P.reading false)
    let j := f (P.reading true)
    have agree : P.x true j T 3 = P.x true i T 3 := by rw [P.observation, P.observation]
    have bound := hard_gap_track_three rfl rfl rfl rfl rfl rfl rfl rfl P.init rfl (P.sched i)
      (P.sol false i) (P.sol true i) (P.sched j) (P.sol true j) agree ⟨P.time.1, ht⟩
      (P.selected hδ hr (by norm_num) false).2 (P.selected hδ hr (by norm_num) true).1
    rw [P.observation, P.observation] at bound
    unfold Trial.gap at sep
    linarith
  · linarith [P.in_band hδ hr ⟨(not_le.mp ht).le, P.time.2⟩]

theorem noise_limit_early (hδ : 0 ≤ δ) (h : AdaptiveTime δ 3) : δ < 303 / 1000 := by
  obtain ⟨t, ht⟩ := h (instancePlant true) startState start_admitted (1881 / 2000)
    (by norm_num) 2 (by norm_num)
  exact noise_case_three hδ ht

end
end OneBitLimits
