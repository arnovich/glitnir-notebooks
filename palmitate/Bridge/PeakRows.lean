module

public import Bridge.Peak
public import Bridge.Profiles

/-! Four pairs of scalar tests for the choice of initial PL lower
bound k as a function of inventory. -/
@[expose] public section
noncomputable section
namespace Bridge

variable {t : ℝ}

set_option maxHeartbeats 600000 in
theorem row_one (hl : 700 ≤ t) (hu : t ≤ 1400) :
    0 ≤ headroom t (0.66*t-390) ∧ 0.66*t-390 ≤ (2*lowA t+5*lowU t)/7 := by
  refine over_interval (fun s => 0 ≤ headroom s (0.66*s-390) ∧
    0.66*s-390 ≤ (2*lowA s+5*lowU s)/7)
    (by norm_num [headroom,line,speed,lowA,lowU]) ?_ hl hu
  intro y hy
  constructor
  · unfold headroom line speed
    field_simp
    ring_nf
    positivity
  · unfold lowA lowU
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 600000 in
theorem row_two (hl : 1400 ≤ t) (hu : t ≤ 2000) :
    0 ≤ headroom t (t-880) ∧ t-880 ≤ (2*lowB t+5*lowU t)/7 := by
  refine over_interval (fun s => 0 ≤ headroom s (s-880) ∧
    s-880 ≤ (2*lowB s+5*lowU s)/7)
    (by norm_num [headroom,line,speed,lowB,lowU]) ?_ hl hu
  intro y hy
  constructor
  · unfold headroom line speed
    field_simp
    ring_nf
    positivity
  · unfold lowB lowU
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 1000000 in
theorem row_three (hl : 2000 ≤ t) (hu : t ≤ 2320) :
    0 ≤ headroom t (1.37*t-1610) ∧ 1.37*t-1610 ≤ highW t := by
  refine over_interval (fun s => 0 ≤ headroom s (1.37*s-1610) ∧
    1.37*s-1610 ≤ highW s)
    (by norm_num [headroom,line,speed,highW,highS,highU,scale]) ?_ hl hu
  intro y hy
  constructor
  · unfold headroom line speed
    field_simp
    ring_nf
    positivity
  · unfold highW highS highU scale
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 1000000 in
theorem row_four_left (hl : 2320 ≤ t) (hu : t ≤ 2500) :
    0 ≤ headroom t (1.70*t-2385) ∧ 1.70*t-2385 ≤ highW t := by
  refine over_interval (fun s => 0 ≤ headroom s (1.70*s-2385) ∧
    1.70*s-2385 ≤ highW s)
    (by norm_num [headroom,line,speed,highW,highS,highU,scale]) ?_ hl hu
  intro y hy
  constructor
  · unfold headroom line speed
    field_simp
    ring_nf
    positivity
  · unfold highW highS highU scale
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 1000000 in
theorem row_four_right (hl : 2500 ≤ t) (hu : t ≤ 2740) :
    0 ≤ headroom t (1.70*t-2385) ∧ 1.70*t-2385 ≤ highW t := by
  refine over_interval (fun s => 0 ≤ headroom s (1.70*s-2385) ∧
    1.70*s-2385 ≤ highW s)
    (by norm_num [headroom,line,speed,highW,highS,highU,scale]) ?_ hl hu
  intro y hy
  constructor
  · unfold headroom line speed
    field_simp
    ring_nf
    positivity
  · unfold highW highS highU scale
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 1000000 in
theorem row_four (hl : 2320 ≤ t) (hu : t ≤ 2740) :
    0 ≤ headroom t (1.70*t-2385) ∧ 1.70*t-2385 ≤ highW t := by
  rcases le_total t 2500 with h | h
  · exact row_four_left hl h
  · exact row_four_right h hu

end Bridge
