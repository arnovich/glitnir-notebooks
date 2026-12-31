module

public import Bridge.Profiles

/-!
# Scalar comparison below 2000 µM of PL and precursors

The saturated progress bound is the larger of two lines. Four intervals
are sufficient. The two lines cross between 1402 and 1403, so we check
both on the overlap. At 1260 we switch between upper bounds on the
two costs. Neither cost needs to reach its own cap there.
-/

@[expose] public section
noncomputable section
namespace Bridge

/-- Clear the positive denominator of the feedback term before checking
the polynomial inequality. -/
def supports (w d J K y : ℝ) : Prop :=
  (d*4.4881 + (0.0006-0.0005999*d)*w*(1+w/1200))*(K+y) < J*y*(1+w/1200)

theorem supports_demand {w d J K y : ℝ} (hw : 0 ≤ w) (h : supports w d J K y) :
    demand w d * (K+y) < J*y := by
  have hp : 0 < 1+w/1200 := by positivity
  have hd : demand w d * (1+w/1200) =
      d*4.4881 + (0.0006-0.0005999*d)*w*(1+w/1200) := by
    unfold demand fastB
    rw [add_mul, mul_assoc d, div_mul_cancel₀ _ hp.ne']
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [mul_right_comm, hd]
  exact h

theorem up_service {d J K y Y : ℝ} (hj : 0 < J) (hk : 0 < K)
    (hy : 0 ≤ y) (hle : y ≤ Y) (h : d * (K+y) < J*y) : d * (K+Y) < J*Y := by
  have hd : d ≤ J := by
    apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hk hy)
    linarith only [h, mul_pos hj hk]
  linarith only [h, mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hle)]

theorem lower_cost {t w s u ds du ms mu a b : ℝ}
    (h : Profile t w s u ds du ms mu) (ha : a ≤ ms) (hb : b ≤ mu) :
    Profile t w s u ds du a b := by
  have hs : t-s-ms ≤ t-s-a := by linarith
  have hu : gapU t s u mu ≤ gapU t s u b := by unfold gapU; linarith
  exact ⟨h.order, h.lower, h.ds_pos, h.du_pos, h.ys.trans hs, h.yu.trans hu,
    up_service (by norm_num) (by norm_num) h.ys hs h.sw,
    up_service (by norm_num) (by norm_num) h.ys hs h.st,
    up_service (by norm_num) (by norm_num) h.yu hu h.uw,
    up_service (by norm_num) (by norm_num) h.yu hu h.ut⟩

theorem profile_of_supports {t w s u ds du ms mu : ℝ} (ht : 0 ≤ t)
    (ho : s ≤ u) (hw : 0 ≤ w) (hs : 0 ≤ ds) (hu : 0 ≤ du)
    (hys : 0 ≤ t-s-ms) (hyu : 0 ≤ gapU t s u mu)
    (sw : supports w ds 3.499 17.52 (t-s-ms)) (st : supports t ds 3.499 17.52 (t-s-ms))
    (uw : supports w du 2.799 23.34 (gapU t s u mu))
    (ut : supports t du 2.799 23.34 (gapU t s u mu)) :
    Profile t w s u ds du ms mu :=
  ⟨ho, hw, hs, hu, hys, hyu, supports_demand hw sw, supports_demand ht st,
    supports_demand hw uw, supports_demand ht ut⟩

set_option maxHeartbeats 3000000 in
theorem initial_profile {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 480) :
    Profile t 0 (lowA t) (lowU t) 0.55 (lowDu t) (195+0.475*t) (152+0.238*t) := by
  refine over_interval (fun x =>
    Profile x 0 (lowA x) (lowU x) 0.55 (lowDu x) (195+0.475*x) (152+0.238*x)) ?_ ?_ hl hu
  · apply profile_of_supports <;> norm_num [gapU, lowA, lowU, lowDu, supports]
  intro y hy
  apply profile_of_supports
  all_goals
    first
    | positivity
    | simp only [gapU, lowA, lowU, lowDu, supports]
      field_simp
      first | apply sub_nonneg.mp | apply sub_pos.mp
      ring_nf
      positivity

set_option maxHeartbeats 4500000 in
theorem ramp_profile {t : ℝ} (hl : 480 ≤ t) (hu : t ≤ 1260) :
    Profile t ((2*lowA t+5*lowU t)/7) (lowA t) (lowU t) 0.55 (lowDu t)
      (195+0.475*t) (152+0.238*t) := by
  refine over_interval (fun x =>
    Profile x ((2*lowA x+5*lowU x)/7) (lowA x) (lowU x) 0.55 (lowDu x)
      (195+0.475*x) (152+0.238*x)) ?_ ?_ hl hu
  · apply profile_of_supports <;> norm_num [gapU, lowA, lowU, lowDu, supports]
  intro y hy
  apply profile_of_supports
  all_goals
    first
    | positivity
    | simp only [gapU, lowA, lowU, lowDu, supports]
      field_simp
      first | apply sub_nonneg.mp | apply sub_pos.mp
      ring_nf
      positivity

set_option maxHeartbeats 4500000 in
theorem flat_profile {t : ℝ} (hl : 1260 ≤ t) (hu : t ≤ 1403) :
    Profile t ((2*lowA t+5*lowU t)/7) (lowA t) (lowU t) 0.55 (lowDu t) 808 451 := by
  refine over_interval (fun x =>
    Profile x ((2*lowA x+5*lowU x)/7) (lowA x) (lowU x) 0.55 (lowDu x) 808 451) ?_ ?_ hl hu
  · apply profile_of_supports <;> norm_num [gapU, lowA, lowU, lowDu, supports]
  intro y hy
  apply profile_of_supports
  all_goals
    first
    | positivity
    | simp only [gapU, lowA, lowU, lowDu, supports]
      field_simp
      first | apply sub_nonneg.mp | apply sub_pos.mp
      ring_nf
      positivity

set_option maxHeartbeats 4500000 in
theorem steep_profile {t : ℝ} (hl : 1402 ≤ t) (hu : t ≤ 2000) :
    Profile t ((2*lowB t+5*lowU t)/7) (lowB t) (lowU t) 0.955 (lowDu t) 808 451 := by
  refine over_interval (fun x =>
    Profile x ((2*lowB x+5*lowU x)/7) (lowB x) (lowU x) 0.955 (lowDu x) 808 451) ?_ ?_ hl hu
  · apply profile_of_supports <;> norm_num [gapU, lowB, lowU, lowDu, supports]
  intro y hy
  apply profile_of_supports
  all_goals
    first
    | positivity
    | simp only [gapU, lowB, lowU, lowDu, supports]
      field_simp
      first | apply sub_nonneg.mp | apply sub_pos.mp
      ring_nf
      positivity

theorem low_profile {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 2000) :
    ∀ s ds, ((s = lowA t ∧ ds = 0.55 ∧ lowB t ≤ lowA t) ∨
      (s = lowB t ∧ ds = 0.955 ∧ lowA t ≤ lowB t)) →
      ∃ w, (w = 0 ∨ w = (2*s+5*lowU t)/7) ∧
        Profile t w s (lowU t) ds (lowDu t) (min 808 (195+0.475*t)) (min 451 (152+0.238*t)) := by
  intro s ds h
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · rcases le_total t 480 with ht | ht
    · exact ⟨0, Or.inl rfl, lower_cost (initial_profile hl ht) (min_le_right _ _) (min_le_right _ _)⟩
    refine ⟨_, Or.inr rfl, ?_⟩
    rcases le_total t 1260 with ht' | ht'
    · exact lower_cost (ramp_profile ht ht') (min_le_right _ _) (min_le_right _ _)
    unfold lowB lowA at h
    exact lower_cost (flat_profile ht' (by linarith only [h])) (min_le_left _ _) (min_le_left _ _)
  · unfold lowA lowB at h
    exact ⟨_, Or.inr rfl, lower_cost (steep_profile (by linarith only [h]) hu)
      (min_le_left _ _) (min_le_left _ _)⟩

end Bridge
