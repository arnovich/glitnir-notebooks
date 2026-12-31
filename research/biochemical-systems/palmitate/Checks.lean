import PalmitateNotebook

/-! Boundary cases, matching histories and exact arithmetic. -/
noncomputable section
namespace TestsBudget
open Budget Bridge Bridge.Reserve Turnover Set

theorem horizon_zero :
    ∃ p v u, Change 0 p v ∧ Budget.Run (fun _ => 0) 0 (p 8000) 0 u ∧
      produced (pools u) 0 = 0 ∧ free (fun _ => 0) u 0 = 0 := by
  obtain ⟨p,v,u,h,k,_⟩ := realized (zero_plan (le_refl 0)) (le_refl 0) (le_refl 0)
  exact ⟨p,v,u,h,k,produced_zero _,by simp [Budget.free,k.eqn.start le_rfl,together]⟩

theorem opening : ¬ InputPlan (stepAt 0 5) 600 := by
  intro h
  have he := h.starts
  norm_num [stepAt] at he

theorem two_jumps :
    InputPlan (fun t => stepAt 60 17 t + stepAt 200 11 t) 600 ∧
    stepAt 60 17 60 + stepAt 200 11 60 = 17 ∧
    stepAt 60 17 600 + stepAt 200 11 600 = 28 := by
  refine ⟨(jump (by norm_num) (by norm_num) (by norm_num)).add
    (jump (by norm_num) (by norm_num) (by norm_num)),?_⟩
  norm_num [stepAt]

theorem credits :
    (2351.04:ℝ)*0.9 - 1524.00001 = 591.93599 ∧
    (2351.04:ℝ)*1 - 1524.00001 = 827.03999 ∧
    (2351.04:ℝ)*0.7 - 1524.00001 = 121.72799 := by norm_num

theorem late_large :
    ∃ p v u, Change 0 p v ∧ Budget.Run (stepAt 600 5000) 5 (p 8000) 600 u ∧
      produced (pools u) 600 < 0.6551 * produced v 600 := by
  obtain ⟨p,v,h⟩ := change_exists (le_refl 0)
  obtain ⟨u,k,hf⟩ := Palmitate.Notebook.terminal_only p v h 5000 (by norm_num)
  exact ⟨p,v,u,h,k,hf⟩

theorem jump_at_cutoff (y : ℝ → Y) (q : ℝ) :
    5 + stepAt 575 q 575 - free (stepAt 575 q) y 575 =
      5 - free (fun _ => 0) y 575 := by
  simp only [Budget.free,add_zero]
  ring

variable {B : ℝ → ℝ} {pre z : ℝ → X} {y : ℝ → Y}
    (h : Change 0 pre z) (k : Budget.Run B 5 (pre 8000) 600 y)
include h k

theorem unused (hc : B 600 ≤ 586.93599) (hp : 0 < free B y 600) :
    produced (pools y) 600 < 0.9*produced z 600 := by
  by_contra! htar
  linarith only [hc,hp,(from_five h k).1 htar]

theorem quiet_prefix (hb : B 575 = 0) :
    produced (pools y) 600 < 0.9*produced z 600 := by
  by_contra! htar
  linarith only [hb,k.free_nonneg (by norm_num : (575:ℝ) ∈ Icc 0 600),(cutoff h k).1 htar]

end TestsBudget
