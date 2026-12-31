import LipidPanel.Propagation
import LipidPanel.Single

/-! # What is identified in the first palmitate series?

At the same deterministic allowance, the numerical gap between
retained fractions can be arbitrarily small. A multiplicative bound on
the odds of retention gives a different answer. Both statements concern
weights in a composition model, not molecule survival probabilities.
-/

namespace LipidPanel
noncomputable section

/-- For a fixed calibration, proportional corrected increases permit
both retention weights to approach 1 in every gap. This construction
places almost all mass outside the measured panel. -/
theorem arbitrarily_close :
    ∃ a b, ∀ η : ℝ, 0 < η → NearFits 5 (factor 0.0354) a b palmA η := by
  have fit : FlexReduced 5 (factor 0.0354)
      (Plan.gains Alternative.aOnlyG id) palmA :=
    Alternative.aOnlyTrace.plan.valid _ _ _ (by decide)
      (by norm_num [factor]) (by norm_num [factor]) Alternative.a_test
  refine ⟨_, fun _ => 1, fun η hη =>
    near_fits_of_reduced fit.2.1 (fun _ => zero_lt_one) ?_ hη⟩
  simpa only [div_one] using fit

/-- Odds within a factor 1.0117 throughout would imply an equal-retention
fit at 5 percent. Five gaps are essential in the numerical comparison. -/
theorem separated_odds :
    ¬ ∃ a b, OddsFits 5 (factor 0.0354) a b palmA 1.0117 := by
  rintro ⟨a, b, run⟩
  exact first_palmitate.1 0.05 le_rfl ⟨a, b,
    run.common (K := 1.00586) (by norm_num) (by norm_num) (by norm_num [factor])⟩

/-- For any explicit choice of mixture weights, one of the five gaps
must violate the cross-product bound. This statement includes the
endpoints, where the odds need not be finite. -/
theorem witness_gap {a b : Fin 10 → ℝ} {x : ℕ → Row (Fin 10)}
    {s r : ℕ → ℝ} {z : ℕ → Fin 10 → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (read : ∀ t ≤ 5, Composition (x t) ∧ Seen (factor 0.0354) a b (palmA t) (x t))
    (move : ∀ t < 5, 0 ≤ s t ∧ s t ≤ 1 ∧ 0 ≤ r t ∧ r t ≤ 1 ∧
      (∀ i, 0 ≤ z t i) ∧ (∑ i, z t i) ≤ 1 ∧
      (x (t+1)).pe = update (s t) (x t).pe (z t) ∧
      (x (t+1)).pg = update (r t) (x t).pg (z t)) :
    ∃ t < 5, ¬ CloseOdds 1.0117 (s t) (r t) := by
  by_contra! h
  refine separated_odds ⟨a, b, by norm_num [factor], ha, hb, x, read, ?_⟩
  intro t ht
  obtain ⟨sp, su, rp, ru, rest⟩ := move t ht
  exact ⟨s t, r t, z t, sp, su, rp, ru, h t ht, rest⟩


/-- The cross-product failure bounds the difference relative to s(1−s).
It yields an absolute bound if one weight is known to be interior. -/
theorem relative_gap {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : ¬ CloseOdds 1.0117 s r) :
    0.0117 * (s * (1-s)) < 1.0117 * |s-r| := by
  by_contra! contra
  apply h
  constructor
  · rcases le_total s r with le | le
    · linarith only [le, mul_nonneg hr (sub_nonneg.mpr hs')]
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at contra
      linarith only [contra, mul_nonneg (sub_nonneg.mpr le) hs]
  · rcases le_total r s with le | le
    · linarith only [le, mul_nonneg hs (sub_nonneg.mpr hr')]
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at contra
      linarith only [contra, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hs')]

/-- Illustrative assumption on the PE weight alone, not inferred from
the observations. The units are fractions of one. -/
theorem interior_gap {s r : ℝ} (hs : 0.05 ≤ s) (hs' : s ≤ 0.95)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (h : ¬ CloseOdds 1.0117 s r) :
    0.000549 < |s-r| := by
  have d := relative_gap (by linarith only [hs]) (by linarith only [hs']) hr hr' h
  linarith only [d, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs')]

end
end LipidPanel
