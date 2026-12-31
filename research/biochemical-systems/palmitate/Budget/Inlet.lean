module

public import Budget.SupplyReader
public import Bridge.Fixed
public import Bridge.Through

/-! A cumulative addition to free 16-CoA, with all transfers and returns
given by the same concentration equations. -/

@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Set MeasureTheory

/-- All later additions in µM. Step functions and integrals of rates
are both included. Neither a uniform bound on rates nor a mesh is used. -/
structure InputPlan (B : ℝ → ℝ) (T : ℝ) : Prop where
  horizon : 0 ≤ T
  starts : B 0 = 0
  increasing : MonotoneOn B (Icc 0 T)

/-- State with the supplied amount removed from the free coordinate. -/
def feed (v : ℝ) : Y := together v 0

def actual (B : ℝ → ℝ) (y : ℝ → Y) (t : ℝ) : Y := y t + feed (B t)

def free (B : ℝ → ℝ) (y : ℝ → Y) (t : ℝ) := y t none + B t

def pools (y : ℝ → Y) (t : ℝ) : X := speciesPart (y t)

def drift (B : ℝ → ℝ) (t : ℝ) (a : Y) := rhs 0 (a + feed (B t))

/-- The nonnegative physical trajectory is actual B y. The continuous
unknown y stores the free coordinate after subtracting cumulative additions. -/
structure Run (B : ℝ → ℝ) (D : ℝ) (x : X) (T : ℝ) (y : ℝ → Y) : Prop where
  plan : InputPlan B T
  eqn : Equation (drift B) (together D x) T y
  positive : ∀ t ∈ Icc 0 T, 0 ≤ actual B y t

variable {B : ℝ → ℝ} {D T t : ℝ} {x : X} {y : ℝ → Y}

theorem actual_eq (B : ℝ → ℝ) (y : ℝ → Y) (t : ℝ) :
    actual B y t = together (free B y t) (pools y t) := by
  ext i
  cases i <;> simp [actual, together, feed, free, pools, speciesPart]

theorem Run.nonneg (h : Budget.Run B D x T y) (ht : t ∈ Icc 0 T) : 0 ≤ pools y t := by
  have hh := h.positive t ht
  rw [actual_eq] at hh
  exact fun i => hh (some i)

theorem Run.free_nonneg (h : Budget.Run B D x T y) (ht : t ∈ Icc 0 T) : 0 ≤ free B y t :=
  h.positive t ht none

theorem Run.initial (h : Budget.Run B D x T y) : pools y 0 = x := by
  rw [pools,h.eqn.start h.plan.horizon]
  rfl

end Budget
