module

public import Budget.Inlet

/-! Integrated linear observations of the donor and all model species. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Set MeasureTheory

def read (a : ℝ) (w : X) : Y →L[ℝ] ℝ :=
  a • (ContinuousLinearMap.proj none : Y →L[ℝ] ℝ) +
    ∑ i, w i • (ContinuousLinearMap.proj (some i) : Y →L[ℝ] ℝ)

theorem read_apply (a : ℝ) (w : X) (x : Y) :
    read a w x = a * x none + total w (speciesPart x) := by
  simp [read, total, speciesPart]

variable {B : ℝ → ℝ} {D T t : ℝ} {x : X} {y : ℝ → Y}

theorem read_rhs (a : ℝ) (w : X) (v : Y) (hv : 0 ≤ v) :
    read a w (rhs 0 v) = system_variant 0 (v none) w (speciesPart v) -
      a * net16 (v none) (speciesPart v) := by
  rw [read_apply]
  have hp := (variant_regular (gamma := 0) le_rfl (hv none)).project w (speciesPart v)
  change a * (-net16 (v none) (speciesPart v)) +
    total w (field (system_variant 0 (v none)) (speciesPart v)) = _
  unfold field
  rw [hp]
  ring

theorem Run.rate (h : Budget.Run B D x T y) (a : ℝ) (w : X) (ht : t ∈ Icc 0 T) :
    read a w (drift B t (y t)) = system_variant 0 (free B y t) w (pools y t) -
      a * net16 (free B y t) (pools y t) := by
  have hr := read_rhs a w _ (h.positive _ ht)
  rw [actual_eq] at hr
  unfold drift
  rw [show y t + feed (B t) = together (free B y t) (pools y t) from actual_eq B y t]
  exact hr

theorem Run.integrable (h : Budget.Run B D x T y) (a : ℝ) (w : X) :
    IntervalIntegrable (fun s => system_variant 0 (free B y s) w (pools y s) -
      a * net16 (free B y s) (pools y s)) volume 0 T := by
  have hr : IntervalIntegrable (fun s => read a w (drift B s (y s))) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.plan.horizon]
    have hi := h.eqn.integrable
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.plan.horizon] at hi
    exact (read a w).integrable_comp hi
  refine IntervalIntegrable.congr ?_ hr
  intro s hs
  rw [uIoc_of_le h.plan.horizon] at hs
  exact h.rate _ _ (Ioc_subset_Icc_self hs)

theorem Run.project (h : Budget.Run B D x T y) (a : ℝ) (w : X) (ht : t ∈ Icc 0 T) :
    a * (y t none - D) + total w (pools y t) - total w x =
      ∫ s in (0:ℝ)..t, system_variant 0 (free B y s) w (pools y s) -
        a * net16 (free B y s) (pools y s) := by
  have hint := h.eqn.integrable.mono_set
    (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le h.plan.horizon).symm ▸ ht))
  have hr := congrArg (read a w) (h.eqn.integral t ht)
  rw [map_add,← (read a w).intervalIntegral_comp_comm hint, read_apply, read_apply] at hr
  change a * y t none + total w (pools y t) =
    a * D + total w x + (∫ s in (0 : ℝ)..t, read a w (drift B s (y s))) at hr
  apply Eq.trans _ (intervalIntegral.integral_congr
    (fun s hs => h.rate a w (uIcc_subset_Icc (left_mem_Icc.mpr h.plan.horizon) ht hs)))
  linarith only [hr]

end Budget
