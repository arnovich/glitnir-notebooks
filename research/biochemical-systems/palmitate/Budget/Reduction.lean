module

public import Budget.Plans
public import Budget.Accounting

/-! Continuity of additions recovers classical equations in the 69 original
coordinates. With no additions the free donor is a depleting reserve. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Set MeasureTheory Filter

variable {B : ℝ → ℝ} {D T t : ℝ} {x : X} {y : ℝ → Y}

theorem Run.smooth_part (h : Budget.Run B D x T y)
    (hc : ContinuousOn B (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt y (rhs 0 (actual B y t)) (Icc 0 T) t := by
  have hh : ContinuousOn (actual B y) (Icc 0 T) := by
    unfold actual
    refine h.eqn.continuous.add (continuousOn_pi.mpr fun i => ?_)
    cases i
    · exact hc
    exact continuousOn_const
  have hr : ContinuousOn (fun s => rhs 0 (actual B y s)) (Icc 0 T) := fun s hs =>
    (Reserve.smooth le_rfl _ (h.positive s hs)).continuousAt.comp_continuousWithinAt (hh s hs)
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hi := (hr.mono (uIcc_subset_Icc (left_mem_Icc.mpr h.plan.horizon) ht)).intervalIntegrable
    (μ := volume)
  have he := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) hi
    (hr.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hr t ht)
  exact (he.const_add _).congr h.eqn.integral (h.eqn.integral t ht)

theorem Run.cost_path (h : Budget.Run B D x T y)
    (hc : ContinuousOn B (Icc 0 T)) :
    CostPath 0 (free B y) T (pools y) := by
  refine ⟨le_rfl,fun _ ht => h.free_nonneg ht,
    (continuousOn_pi.mp h.eqn.continuous none).add hc,?_⟩
  intro t ht
  have hd := h.smooth_part hc ht
  rw [actual_eq] at hd
  exact ⟨h.nonneg ht,hasDerivWithinAt_pi.mpr fun i =>
    hasDerivWithinAt_pi.mp hd (some i)⟩

theorem Run.reserve (h : Budget.Run (fun _ => 0) D x T y) :
    Reserve 0 T (fun s => y s none) (pools y) := by
  have hp := h.cost_path continuousOn_const
  have he : free (fun _ => 0) y = fun s => y s none := by ext; simp [free]
  rw [he] at hp
  refine ⟨hp,?_⟩
  intro t ht
  have hd := h.smooth_part continuousOn_const ht
  rw [actual_eq,he] at hd
  exact hasDerivWithinAt_pi.mp hd none

/-- With no replenishment the new solution agrees on the whole
interval with any depleting-reserve solution from those same data. -/
theorem Run.matches_reserve {z : ℝ → X} {d : ℝ → ℝ}
    (h : Budget.Run (fun _ => 0) D x T y)
    (k : Reserve 0 T d z) (hd : d 0 = D) (hx : z 0 = x) :
    EqOn (fun s => y s none) d (Icc 0 T) ∧ EqOn (pools y) z (Icc 0 T) :=
  h.reserve.unique k (by rw [hd,h.eqn.start h.plan.horizon]; rfl) (h.initial.trans hx.symm)

end Budget
