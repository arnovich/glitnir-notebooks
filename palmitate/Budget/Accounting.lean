module

public import Budget.Ledger

/-!
# Free donor, net binding and net external use

The initial reserve, subsequent additions and remaining free donor
are three distinct quantities. Although net binding can have either
sign, the free-donor equation determines its integral exactly.
-/

@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Reserve Species Set MeasureTheory

variable {B : ℝ → ℝ} {D T t : ℝ} {x : X} {y : ℝ → Y}

theorem Run.net_rate (k : Budget.Run B D x T y) (ht : t ∈ Icc 0 T) :
    system_variant 0 (free B y t) 0 (pools y t) - (-1) * net16 (free B y t) (pools y t) =
      net16 (free B y t) (pools y t) := by
  rw [← (variant_regular (gamma := 0) le_rfl (k.free_nonneg ht)).project]
  simp [total]

theorem Run.integrable_net16 (k : Budget.Run B D x T y) :
    IntervalIntegrable (fun s => net16 (free B y s) (pools y s)) volume 0 T := by
  apply IntervalIntegrable.congr _ (k.integrable (-1) 0)
  intro s hs
  rw [uIoc_of_le k.plan.horizon] at hs
  exact k.net_rate (Ioc_subset_Icc_self hs)

/-- Free 16-CoA not recovered at time t equals cumulative net
binding. This includes dissociation returns at both enzymes. -/
theorem Run.net_integral (k : Budget.Run B D x T y) (ht : t ∈ Icc 0 T) :
    (∫ s in (0:ℝ)..t, net16 (free B y s) (pools y s)) = D + B t - free B y t := by
  have he := (k.project (-1) 0 ht).trans (intervalIntegral.integral_congr
    (fun s hs => k.net_rate (uIcc_subset_Icc (left_mem_Icc.mpr k.plan.horizon) ht hs)))
  rw [← he]
  simp [total,free]

/-- Counting every supplied molecule as net use overstates the latter
precisely when free donor remains. -/
theorem Run.strict_iff (k : Budget.Run B D x T y) (ht : t ∈ Icc 0 T) :
    (∫ s in (0:ℝ)..t, net16 (free B y s) (pools y s)) < D + B t ↔
      0 < free B y t := by
  rw [k.net_integral ht]
  constructor <;> intro hp <;> linarith only [hp]

end Budget
