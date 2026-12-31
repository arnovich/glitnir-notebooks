module

public import Bridge.Profiles

/-!
# Scalar estimates on the upper comparison curves

After multiplying by the positive feedback denominator the strict
margin has degree twenty-one. Four intervals suffice for a proof by
nonnegative coefficients in a half-line variable.
-/

@[expose] public section
noncomputable section
namespace Bridge

/-- Aggregate PL profile in the coordinate x = (t - 2000) / 1000. -/
def scaledPL (x : ℝ) :=
  (8105 + 8450.41*x + 2745.67*x^2 + 45617.28*x^3 - 408151.06*x^4 +
    1315409.1*x^5 - 1820772.93*x^6 + 924980.78*x^7) / 7

theorem highW_scaled (t : ℝ) : highW t = scaledPL (scale t) := by
  unfold highW highS highU scaledPL
  ring

def recoveryMargin (x : ℝ) :=
  (0.03768 + 0.14415*x) * 4.4881 -
    (0.05384 + 0.25968*x - 2.67852*x^2 + 43.19272*x^3 - 251.99955*x^4 +
      708.08478*x^5 - 950.24538*x^6 + 493.84048*x^7) *
      (4.4881 - 0.0005999 * scaledPL x * (1 + scaledPL x / 1200))

set_option maxHeartbeats 6000000 in
theorem recovery_first {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 0.25) :
    0 < recoveryMargin x := by
  refine over_interval (fun s => 0 < recoveryMargin s)
    (by norm_num [recoveryMargin, scaledPL]) ?_ hl hu
  intro y hy
  unfold recoveryMargin scaledPL
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 6000000 in
theorem recovery_second {x : ℝ} (hl : 0.25 ≤ x) (hu : x ≤ 0.5) :
    0 < recoveryMargin x := by
  refine over_interval (fun s => 0 < recoveryMargin s)
    (by norm_num [recoveryMargin, scaledPL]) ?_ hl hu
  intro y hy
  unfold recoveryMargin scaledPL
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 6000000 in
theorem recovery_third {x : ℝ} (hl : 0.5 ≤ x) (hu : x ≤ 0.65) :
    0 < recoveryMargin x := by
  refine over_interval (fun s => 0 < recoveryMargin s)
    (by norm_num [recoveryMargin, scaledPL]) ?_ hl hu
  intro y hy
  unfold recoveryMargin scaledPL
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 6000000 in
theorem recovery_last {x : ℝ} (hl : 0.65 ≤ x) (hu : x ≤ 0.74) :
    0 < recoveryMargin x := by
  refine over_interval (fun s => 0 < recoveryMargin s)
    (by norm_num [recoveryMargin, scaledPL]) ?_ hl hu
  intro y hy
  unfold recoveryMargin scaledPL
  field_simp
  ring_nf
  positivity

theorem recovery_positive {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 0.74) :
    0 < recoveryMargin x := by
  rcases le_total x 0.25 with ha | ha
  · exact recovery_first hl ha
  rcases le_total x 0.5 with hb | hb
  · exact recovery_second ha hb
  rcases le_total x 0.65 with hc | hc
  · exact recovery_third hb hc
  exact recovery_last hc hu

structure RecoveryRanges (t : ℝ) : Prop where
  balance : 95 ≤ remaining t
  floor : 0.00014415 * 370 ≤ recovery t
  lower : 0 ≤ highW t
  upper : highW t ≤ 2740
  slope : 0.53 * (890-highW t) ≤ -fraction t * (2560+highW t)
  saturated : t - 920 ≤ highS t

set_option maxHeartbeats 3000000 in
theorem recovery_ranges_left {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2500) :
    RecoveryRanges t := by
  refine over_interval RecoveryRanges
    (by constructor <;> norm_num [highW_scaled, scaledPL, fraction, highS, recovery,
      remaining, scale]) ?_ hl hu
  intro y hy
  constructor <;> simp only [highW_scaled, scaledPL, fraction, highS, recovery, remaining, scale]
  all_goals apply sub_nonneg.mp; field_simp; ring_nf; positivity

set_option maxHeartbeats 3000000 in
theorem recovery_ranges_right {t : ℝ} (hl : 2500 ≤ t) (hu : t ≤ 2740) :
    RecoveryRanges t := by
  refine over_interval RecoveryRanges
    (by constructor <;> norm_num [highW_scaled, scaledPL, fraction, highS, recovery,
      remaining, scale]) ?_ hl hu
  intro y hy
  constructor <;> simp only [highW_scaled, scaledPL, fraction, highS, recovery, remaining, scale]
  all_goals apply sub_nonneg.mp; field_simp; ring_nf; positivity

theorem recovery_ranges {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2740) :
    RecoveryRanges t :=
  (le_total t 2500).elim (recovery_ranges_left hl) (fun h => recovery_ranges_right h hu)

theorem recovery_speed {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2740) (hw : 0 ≤ highW t) :
    recovery t * (fastB (highW t) - 0.0005999 * highW t) <
      fraction t * fastB (highW t) := by
  have hp := recovery_positive (x := scale t)
    (by unfold scale; linarith only [hl]) (by unfold scale; linarith only [hu])
  have hd : 0 < 1 + highW t / 1200 := by positivity
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [← sub_pos]
  convert hp using 1
  unfold fastB recovery fraction recoveryMargin
  rw [← highW_scaled]
  field_simp
  ring

/-- Scalar inequalities used at first contact with the upper profile. -/
theorem recovery_profile {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2740) :
    0 ≤ fraction t ∧ fraction t ≤ 0.55 ∧ 95 ≤ remaining t ∧
    0.00014415*370 ≤ recovery t ∧
    recovery t * (fastB (highW t) - 0.0005999 * highW t) < fraction t * fastB (highW t) ∧
    slopeAt (highW t) ≤ -fraction t ∧ 0 ≤ highW t ∧ highW t ≤ 2740 := by
  have h := recovery_ranges hl hu
  have hw := h.lower
  refine ⟨?_, ?_, h.balance, h.floor, recovery_speed hl hu hw, ?_, hw, h.upper⟩
  · unfold fraction scale
    linarith only [hl]
  · unfold fraction scale
    linarith only [hu]
  · exact (div_le_iff₀ (by positivity : 0 < 2560 + highW t)).mpr h.slope

end Bridge
