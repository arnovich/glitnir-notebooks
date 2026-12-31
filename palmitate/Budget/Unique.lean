module

public import Budget.Mass
public import Budget.Positive

/-! Any nondecreasing cumulative addition gives exactly one nonnegative
trajectory on its finite horizon. The physical donor may jump. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Set MeasureTheory

variable {B : ℝ → ℝ} {D T R t : ℝ} {x : X} {y : ℝ → Y} {v : Y}

theorem mass_bound {F : ℝ → Y → Y}
    (hy : Equation F v T y)
    (rate : ∀ s ∈ Icc 0 T, mass (F s (y s)) ≤ 0) (ht : t ∈ Icc 0 T) :
    mass (y t) ≤ mass v := by
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he := correct_change hy ha ht mass
  rw [hy.start (ht.1.trans ht.2)] at he
  have hn := intervalIntegral.integral_nonneg (μ := volume) (f := fun s => -mass (F s (y s)))
    ht.1 (fun s hs => neg_nonneg.mpr (rate s (Icc_subset_Icc_right ht.2 hs)))
  rw [intervalIntegral.integral_neg,← he] at hn
  exact sub_nonpos.mp (neg_nonneg.mp hn)

def radius (B : ℝ → ℝ) (T : ℝ) (v : Y) := mass v + 7 * B T

theorem InputPlan.radius_nonneg (h : InputPlan B T) (hv : 0 ≤ v) :
    0 ≤ radius B T v :=
  add_nonneg ((hv none).trans (component_bound hv none))
    (mul_nonneg (by norm_num) (h.bounds (right_mem_Icc.mpr h.horizon)).1)

theorem InputPlan.exact_clip (h : InputPlan B T) (ht : t ∈ Icc 0 T)
    (hp : 0 ≤ actual B y t) (hm : mass (y t) ≤ mass v) :
    clip (radius B T v) (actual B y t) = actual B y t := by
  have he : mass (actual B y t) = mass (y t) + 7*B t := by
    rw [actual,map_add,feed_mass]
  ext i
  have hhi := component_bound hp i
  rw [he] at hhi
  have hcap : actual B y t i ≤ radius B T v := hhi.trans
    (add_le_add hm (mul_le_mul_of_nonneg_left (h.bounds ht).2 (by norm_num)))
  rw [clip, max_eq_left (show 0 ≤ actual B y t i from hp i),min_eq_left hcap]

theorem replace_drift {F G : ℝ → Y → Y} (ht : 0 ≤ T) (hy : Equation F v T y)
    (he : ∀ s ∈ Icc 0 T, F s (y s) = G s (y s)) : Equation G v T y := by
  refine ⟨hy.continuous,IntervalIntegrable.congr ?_ hy.integrable,?_⟩
  · intro s hs
    rw [uIoc_of_le ht] at hs
    exact he _ (Ioc_subset_Icc_self hs)
  intro t h
  rw [hy.integral t h]
  exact congrArg (v + ·) (intervalIntegral.integral_congr
    fun s hs => he s (uIcc_subset_Icc (left_mem_Icc.mpr ht) h hs))

theorem start_positive (hd : 0 ≤ D) (hx : 0 ≤ x) : 0 ≤ together D x := by
  intro i
  cases i
  · exact hd
  exact hx _

theorem InputPlan.exists_run (h : InputPlan B T) (hd : 0 ≤ D) (hx : 0 ≤ x) :
    ∃ y, Budget.Run B D x T y := by
  have hv := start_positive hd hx
  have hr := h.radius_nonneg hv
  obtain ⟨_,hu⟩ := h.uniform hr
  obtain ⟨u,hy⟩ := hu.exists_solution (together D x)
  have hp := fun t ht => h.positive hr hv hy (t := t) ht
  refine ⟨u,h,replace_drift h.horizon hy ?_,hp⟩
  intro t ht
  have hm := mass_bound hy (fun s _ => by
    unfold truncated
    exact mass_rate (clip_mem hr (u s + feed (B s))).1) ht
  unfold truncated drift
  exact congrArg (rhs 0) (h.exact_clip ht (hp t ht) hm)

theorem Run.truncation (h : Budget.Run B D x T y) :
    Equation (truncated B (radius B T (together D x))) (together D x) T y := by
  apply replace_drift h.plan.horizon h.eqn
  intro t ht
  have hm := mass_bound h.eqn (fun s hs => by
    unfold drift
    exact mass_rate (show 0 ≤ y s + feed (B s) from h.positive s hs)) ht
  unfold truncated drift
  exact congrArg (rhs 0) (h.plan.exact_clip ht (h.positive t ht) hm).symm

theorem Run.unique {u : ℝ → Y} (h : Budget.Run B D x T y) (k : Budget.Run B D x T u) :
    EqOn y u (Icc 0 T) := by
  have hv := h.positive 0 (left_mem_Icc.mpr h.plan.horizon)
  have he : feed 0 = 0 := by ext i; cases i <;> rfl
  rw [actual,h.plan.starts,he,add_zero,h.eqn.start h.plan.horizon] at hv
  obtain ⟨_,hc⟩ := h.plan.uniform (h.plan.radius_nonneg hv)
  exact hc.unique h.truncation k.truncation

end Budget
