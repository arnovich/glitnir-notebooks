module

public import Bridge.Join

/-!
# An additional comparison curve for unsaturated progress

The variable t is total inventory in µM. Choose a line, then a cubic,
then a line. Each piece supplies the required rate inequalities on its
closed interval, including the two shared endpoints.
-/

@[expose] public section
noncomputable section
namespace Bridge.FiniteCurves

def early (t : ℝ) := -184.184 + 0.533 * t
def middle (t : ℝ) := -183 + 1000 * (0.5026*(t/1000) + 0.0512*(t/1000)^2 + 0.0435*(t/1000)^3)
def slope (t : ℝ) := 0.5026 + 0.1024*(t/1000) + 0.1305*(t/1000)^2
def late (t : ℝ) := middle 1750 + (t - 1750)
def after (t : ℝ) := if t ≤ 1750 then middle t else late t
def target (t : ℝ) := if t ≤ 400 then early t else after t

def mean (s u : ℝ) := (2*s + 5*u)/7

/-- Multiply the demand comparison by the two positive denominators. -/
def clears (w d y : ℝ) :=
  (4.4881*d + (0.0006 - 0.0005999*d)*w*(1+w/1200)) * (14+y) <
    2.799*y*(1+w/1200)

structure Test (t s u d w m n : ℝ) : Prop where
  order : s ≤ u
  gap : 23.34 ≤ gapU t s u n
  amount : 0 ≤ t-u-m
  speed : 0 ≤ d
  pos : 0 ≤ w
  stock : t ≤ w + 737
  checkW : clears w d (t-u-m)
  checkT : clears t d (t-u-m)

variable {t : ℝ}

set_option maxHeartbeats 1500000 in
theorem first_range (hl : 186 ≤ t) (hu : t ≤ 400) :
    Test t (lowA t) (early t) 0.533 0 (135+0.274*t) (152+0.238*t) := by
  refine over_interval (fun x =>
    Test x (lowA x) (early x) 0.533 0 (135+0.274*x) (152+0.238*x))
    (by constructor <;> norm_num [early, lowA, gapU, clears]) ?_ hl hu
  intro y hy
  constructor
  case pos => exact le_rfl
  case speed => norm_num
  case stock => field_simp; linarith only [hy]
  all_goals simp only [early, lowA, gapU, clears]
  all_goals first | apply sub_pos.mp | apply sub_nonneg.mp
  all_goals field_simp; ring_nf; positivity

set_option maxHeartbeats 3000000 in
theorem second_range (hl : 400 ≤ t) (hu : t ≤ 1102) :
    Test t (lowA t) (middle t) (slope t) (mean (lowA t) (middle t))
      (135+0.274*t) (152+0.238*t) := by
  refine over_interval (fun x =>
    Test x (lowA x) (middle x) (slope x) (mean (lowA x) (middle x))
      (135+0.274*x) (152+0.238*x))
    (by constructor <;> norm_num [middle, slope, lowA, mean, gapU, clears]) ?_ hl hu
  intro y hy
  constructor <;> simp only [middle, slope, lowA, mean, gapU, clears]
  all_goals first | apply sub_pos.mp | apply sub_nonneg.mp
  all_goals field_simp; ring_nf; positivity

set_option maxHeartbeats 3000000 in
theorem third_range (hl : 1102 ≤ t) (hu : t ≤ 1403) :
    Test t (lowA t) (middle t) (slope t) (mean (lowA t) (middle t)) 437 451 := by
  refine over_interval (fun x =>
    Test x (lowA x) (middle x) (slope x) (mean (lowA x) (middle x)) 437 451)
    (by constructor <;> norm_num [middle, slope, lowA, mean, gapU, clears]) ?_ hl hu
  intro y hy
  constructor <;> simp only [middle, slope, lowA, mean, gapU, clears]
  all_goals first | apply sub_pos.mp | apply sub_nonneg.mp
  all_goals field_simp; ring_nf; positivity

theorem fourth_stock (hl : 1403 ≤ t) (hu : t ≤ 1750) :
    t ≤ mean (lowB t) (middle t) + 737 := by
  rcases le_total t 1576 with ha | ha
  · refine over_interval (fun x => x ≤ mean (lowB x) (middle x) + 737)
      (by norm_num [middle, lowB, mean]) ?_ hl ha
    intro y hy
    unfold middle lowB mean
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity
  · refine over_interval (fun x => x ≤ mean (lowB x) (middle x) + 737)
      (by norm_num [middle, lowB, mean]) ?_ ha hu
    intro y hy
    unfold middle lowB mean
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 3000000 in
theorem fourth_range (hl : 1403 ≤ t) (hu : t ≤ 1750) :
    Test t (lowB t) (middle t) (slope t) (mean (lowB t) (middle t)) 437 451 := by
  refine over_interval (fun x =>
    Test x (lowB x) (middle x) (slope x) (mean (lowB x) (middle x)) 437 451)
    (by constructor <;> norm_num [middle, slope, lowB, mean, gapU, clears]) ?_ hl hu
  intro y hy
  constructor
  case stock =>
    apply fourth_stock
    all_goals field_simp; linarith only [hy]
  all_goals simp only [middle, slope, lowB, mean, gapU, clears]
  all_goals first | apply sub_pos.mp | apply sub_nonneg.mp
  all_goals field_simp; ring_nf; positivity

theorem fifth_range (hl : 1750 ≤ t) (hu : t ≤ 2740) :
    Test t (t-920) (late t) 1 (mean (t-920) (late t)) 437 451 := by
  refine over_interval (fun x =>
    Test x (x-920) (late x) 1 (mean (x-920) (late x)) 437 451)
    (by constructor <;> norm_num [late, middle, mean, gapU, clears]) ?_ hl hu
  intro y hy
  constructor
  case speed => norm_num
  all_goals simp only [late, middle, mean, gapU, clears]
  all_goals first | apply sub_pos.mp | apply sub_nonneg.mp
  all_goals field_simp; ring_nf; positivity

theorem join_first : early 400 = middle 400 := by norm_num [early, middle]
theorem join_last : middle 1750 = late 1750 := by simp [late]

theorem target_early (h : t ≤ 400) : target t = early t := ite_eq_left h

theorem target_middle (hl : 400 ≤ t) (hu : t ≤ 1750) : target t = middle t := by
  rcases hl.eq_or_lt with rfl | hl
  · exact (target_early le_rfl).trans join_first
  simp [target, after, ite_eq_right hl.not_ge, hu]

theorem target_late (h : 1750 ≤ t) : target t = late t := by
  rcases h.eq_or_lt with rfl | h
  · exact (target_middle (by norm_num) le_rfl).trans join_last
  have hn : ¬ t ≤ 400 := by linarith only [h]
  simp [target, after, hn, h.not_ge]

theorem target_continuous : Continuous target := by
  have ha : Continuous after :=
    Continuous.if_le (f' := middle) (g' := late) (by unfold middle; fun_prop)
      (by unfold late; fun_prop) continuous_id continuous_const (fun _ h => h ▸ join_last)
  refine Continuous.if_le (f' := early) (g' := after) (by unfold early; fun_prop)
    ha continuous_id continuous_const ?_
  intro x hx
  rw [hx]
  rw [after, ite_eq_left (by norm_num)]
  exact join_first

theorem early_deriv (t : ℝ) : HasDerivAt early 0.533 t := by
  apply (((hasDerivAt_id' t).const_mul 0.533).const_add (-184.184)).congr_deriv
  ring

theorem middle_deriv (t : ℝ) : HasDerivAt middle (slope t) t := by
  have h := (hasDerivAt_id' t).div_const 1000
  apply (((((h.const_mul 0.5026).add ((h.pow 2).const_mul 0.0512)).add
    ((h.pow 3).const_mul 0.0435)).const_mul 1000).const_add (-183)).congr_deriv
  unfold slope
  ring

theorem late_deriv (t : ℝ) : HasDerivAt late 1 t :=
  ((hasDerivAt_id' t).sub_const 1750).const_add _

end Bridge.FiniteCurves
