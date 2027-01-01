import Mathlib

/-! Comparison facts for real functions on `t ≥ 0`. -/

namespace Rebound
open Set Filter Topology

/-- `f` has derivative `f'` at every `t ≥ 0`, one-sided at zero. -/
abbrev Moves (f f' : ℝ → ℝ) : Prop := ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t

theorem Moves.continuousOn {f f' : ℝ → ℝ} (h : Moves f f') : ContinuousOn f (Ici 0) :=
  fun t ht => (h t ht).continuousWithinAt

/-- A function that would rise whenever it touches the level `m` never falls through it. -/
theorem Moves.stays_above {f f' : ℝ → ℝ} (h : Moves f f') {m T : ℝ} (hT : 0 ≤ T)
    (h0 : m ≤ f T) (hb : ∀ t ≥ T, f t = m → 0 < f' t) : ∀ t ≥ T, m ≤ f t := by
  intro t ht
  have key := image_le_of_deriv_right_lt_deriv_boundary' (a := T) (b := t)
    (f := fun s => -f s) (f' := fun s => -f' s) (B := fun _ => -m) (B' := fun _ => 0)
    (h.continuousOn.neg.mono fun s hs => hT.trans hs.1)
    (fun s hs => ((h s (hT.trans hs.1)).neg.mono (Ici_subset_Ici.mpr (hT.trans hs.1))))
    (by simpa using h0) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s hs e => by simpa using hb s hs.1 (by simpa using e)) ⟨ht, le_rfl⟩
  simpa using key

/-- A lower bound on the rate gives a lower bound on the change. -/
theorem Moves.grows {f f' : ℝ → ℝ} (h : Moves f f') {s T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ t ≥ T, s ≤ f' t) : ∀ t ≥ T, f T + s * (t - T) ≤ f t := by
  intro t ht
  have key := image_le_of_deriv_right_le_deriv_boundary (a := T) (b := t)
    (f := fun u => -f u) (f' := fun u => -f' u) (B := fun u => -(f T + s * (u - T)))
    (B' := fun _ => -s)
    (h.continuousOn.neg.mono fun u hu => hT.trans hu.1)
    (fun u hu => ((h u (hT.trans hu.1)).neg.mono (Ici_subset_Ici.mpr (hT.trans hu.1))))
    (by simp) (by fun_prop)
    (fun u _ => ((((hasDerivAt_id u).sub_const T).const_mul s).const_add
      (f T)).neg.hasDerivWithinAt.congr_deriv (by simp))
    (fun u hu => neg_le_neg (hs u hu.1)) ⟨ht, le_rfl⟩
  linarith

/-- If `f` rises at least at rate `s` whenever it is below `Z`, it ends up above `Z`. -/
theorem Moves.eventually_above {f f' : ℝ → ℝ} (h : Moves f f') {s Z T : ℝ} (hT : 0 ≤ T)
    (hs : 0 < s) (hb : ∀ t ≥ T, f t ≤ Z → s ≤ f' t) : ∃ U ≥ T, ∀ t ≥ U, Z ≤ f t := by
  by_cases hit : ∃ U ≥ T, Z ≤ f U
  · obtain ⟨U, hU, hZ⟩ := hit
    exact ⟨U, hU, h.stays_above (hT.trans hU) hZ fun t ht e =>
      hs.trans_le (hb t (hU.trans ht) e.le)⟩
  · push Not at hit
    have g := h.grows hT fun t ht => hb t ht (hit t ht).le
    have hle : T ≤ T + |Z - f T| / s := le_add_of_nonneg_right (by positivity)
    have a := g _ hle
    have b := hit _ hle
    have : s * (T + |Z - f T| / s - T) = |Z - f T| := by field_simp; ring
    linarith [le_abs_self (Z - f T)]

theorem Moves.neg {f f' : ℝ → ℝ} (h : Moves f f') : Moves (fun t => -f t) fun t => -f' t :=
  fun t ht => (h t ht).neg

theorem Moves.eventually_below {f f' : ℝ → ℝ} (h : Moves f f') {s Z T : ℝ} (hT : 0 ≤ T)
    (hs : 0 < s) (hb : ∀ t ≥ T, Z ≤ f t → f' t ≤ -s) : ∃ U ≥ T, ∀ t ≥ U, f t ≤ Z := by
  obtain ⟨U, hU, k⟩ := h.neg.eventually_above (Z := -Z) hT hs fun t ht e => by
    linarith [hb t ht (by linarith)]
  exact ⟨U, hU, fun t ht => by linarith [k t ht]⟩

/-- Growth at a positive rate from some time on passes every level for good. -/
theorem Moves.passes {f f' : ℝ → ℝ} (h : Moves f f') {s T : ℝ} (hT : 0 ≤ T) (hs : 0 < s)
    (hb : ∀ t ≥ T, s ≤ f' t) (M : ℝ) : ∃ U ≥ T, ∀ t ≥ U, M ≤ f t :=
  h.eventually_above hT hs fun t ht _ => hb t ht

end Rebound
