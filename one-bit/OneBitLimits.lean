import OneBitLimits.Radius

/-! # Necessary limits for a single noisy observation

A uniform guarantee allows choosing both schedules and the decision function from the
known data. It fixes the observation time and error radius across the family. For the
radius alone, even this restriction on time can be dropped, see `radius` and
`radius_early`. These are necessary bounds. They need no assumption on achievability.
-/

namespace OneBitLimits
open MissingBit Set
noncomputable section
variable {T δ s : ℝ}

/-- The strong linear step rules out late observations, including perfect ones. -/
theorem late_observation (hδ : 0 ≤ δ)
    (h : Feasible (instancePlant false) startState (101 / 100) 1 T δ 4) :
    T < 39 / 10 := by
  obtain ⟨P, f, h⟩ := h
  by_contra! hle
  exact cubic_deadline rfl rfl rfl rfl rfl rfl rfl rfl P.init rfl (P.sched _) (P.sched _)
    (P.sol false _) (P.sol true _) (P.same_before _ _ hle)
    (P.selected hδ h (by norm_num) false).2 (P.selected hδ h (by norm_num) true).1

/-- The strong linear step rules out late observations, including perfect ones. -/
theorem late_observation_early (hδ : 0 ≤ δ)
    (h : Feasible (instancePlant false) startState (101 / 100) 1 T δ 3) :
    T < 587 / 200 := by
  obtain ⟨P, f, h⟩ := h
  by_contra! hle
  exact cubic_deadline_early rfl rfl rfl rfl rfl rfl rfl rfl P.init rfl (P.sched _) (P.sched _)
    (P.sol false _) (P.sol true _) (P.same_before _ _ hle)
    (P.selected hδ h (by norm_num) false).2 (P.selected hδ h (by norm_num) true).1

/-- Upper envelopes on twice the possible radius for any fixed time up to tracking. -/
theorem frontier (hs : s ∈ Icc (3 : ℝ) 4) (hδ : 0 ≤ δ) (h : Uniform T δ s) (ht : T ≤ s) :
    2 < T ∧ 2 * δ < min (errorEnvelope T) (lateEnvelope (s - T)) :=
  noise_joint hs hδ
    (h (instancePlant true) startState start_admitted (1881 / 2000) (by norm_num) 2 (by norm_num)) ht

/-- Necessary conditions for tracking on the whole interval [4,25]. -/
theorem limits (hδ : 0 ≤ δ) (h : Uniform T δ 4) :
    2 < T ∧ T < 39 / 10 ∧ δ < 183 / 500 ∧
    2 * δ < min (errorEnvelope T) (lateEnvelope (4 - T)) := by
  have ht := late_observation hδ
    (h (instancePlant false) startState start_admitted _ (by norm_num) _ (by norm_num))
  have hg := frontier (by norm_num) hδ h (by linarith)
  exact ⟨hg.1, ht, radius hδ h.adaptive, hg.2⟩

/-- Necessary conditions for tracking on the whole interval [3,25]. -/
theorem limits_early (hδ : 0 ≤ δ) (h : Uniform T δ 3) :
    2 < T ∧ T < 587 / 200 ∧ δ < 579 / 2000 ∧
    2 * δ < min (errorEnvelope T) (lateEnvelope (3 - T)) := by
  have ht := late_observation_early hδ
    (h (instancePlant false) startState start_admitted _ (by norm_num) _ (by norm_num))
  have hg := frontier (by norm_num) hδ h (by linarith)
  exact ⟨hg.1, ht, radius_early hδ h.adaptive, hg.2⟩

theorem radius_by_34 (hδ : 0 ≤ δ) (h : Uniform T δ 4) (hT : T ≤ 17 / 5) : δ < 44 / 125 := by
  have est : errorEnvelope T ≤ 704 / 1000 :=
    (errorEnvelope_bound hT (by norm_num)).trans (by norm_num)
  linarith only [est, (lt_min_iff.mp (limits hδ h).2.2.2).1]

theorem radius_from_385 (hδ : 0 ≤ δ) (h : Uniform T δ 4) (hT : 77 / 20 ≤ T) :
    δ < 123 / 500 := by
  have ht := (limits hδ h).2.1
  have est : lateEnvelope (4 - T) ≤ 492 / 1000 :=
    lateEnvelope_max (by norm_num : (0 : ℝ) < 15 / 100) ⟨by linarith, by linarith⟩ (by norm_num)
      (lateEnvelope_check (by norm_num) (by norm_num))
  linarith only [est, (lt_min_iff.mp (limits hδ h).2.2.2).2]

/-- Family upper bound for a decision no later than 3.43, with tracking from 4. -/
theorem radius_by_343 (hδ : 0 ≤ δ) (h : Uniform T δ 4) (hT : T ≤ 343 / 100) :
    δ < 707 / 2000 := by
  have est : errorEnvelope T ≤ 707 / 1000 :=
    (errorEnvelope_bound hT (by norm_num)).trans (by norm_num)
  linarith only [est, (lt_min_iff.mp (limits hδ h).2.2.2).1]

/-- Family upper bound for a decision no later than 2.45, with tracking from 3. -/
theorem radius_by_245 (hδ : 0 ≤ δ) (h : Uniform T δ 3) (hT : T ≤ 49 / 20) :
    δ < 2119 / 10000 := by
  have est : errorEnvelope T ≤ 2119 / 5000 :=
    (errorEnvelope_bound hT (by norm_num)).trans (by norm_num)
  linarith only [est, (lt_min_iff.mp (limits_early hδ h).2.2.2).1]

end
end OneBitLimits
