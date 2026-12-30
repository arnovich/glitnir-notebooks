import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Semicontinuity.Basic

/-! # A plant with a disturbance and a production input

Time runs from 0 to 25. The state coordinates are substrate S, biomass X,
enzyme E and metabolite M, in this order. A fixed parameter vector is
shared by the two histories. The coefficient k is the reciprocal of the
saturation constant. Setting k to zero gives linear removal exactly.
-/

namespace MissingBit
noncomputable section
open Set MeasureTheory
open scoped NNReal

abbrev State := Fin 4 → ℝ
abbrev horizon := Icc (0 : ℝ) 25

/-- Fixed coefficients and their closed ranges. -/
structure Plant where
  a : ℝ
  b : ℝ
  decay : ℝ
  rate : ℝ
  loss : ℝ
  burden : ℝ
  scale : ℝ
  power : ℝ
  k : ℝ
  ha : a ∈ Icc (99 / 100) (101 / 100)
  hb : b ∈ Icc (99 / 100) (101 / 100)
  hdecay : decay ∈ Icc (198 / 25) (202 / 25)
  hrate : rate ∈ Icc (49 / 1000) (51 / 1000)
  hloss : loss ∈ Icc 0 (1 / 100000)
  hburden : burden ∈ Icc (19 / 100) (21 / 100)
  hscale : scale ∈ Icc (99 / 100) (101 / 100)
  hpower : power ∈ Icc (199 / 100) (201 / 100)
  hk : k ∈ Icc 0 (1 / 20)

/-- The same initial state is used in each history. -/
structure Initial (x : State) : Prop where
  s : x 0 ∈ Icc (899 / 1000) (901 / 1000)
  biomass : x 1 ∈ Icc (99 / 1000) (101 / 1000)
  e : x 2 ∈ Icc (49 / 50) (51 / 50)
  m : x 3 ∈ Icc (3 / 5) (7 / 5)

def growth (p : Plant) (x : State) : ℝ :=
  p.rate * x 0 * (1 - p.burden * (x 2) ^ p.power /
    (p.scale ^ p.power + (x 2) ^ p.power))

def removal (p : Plant) (d m : ℝ) : ℝ := d * m / (1 + p.k * m)

/-- Given instantaneous demand and production, the four rates. -/
def field (p : Plant) (d v : ℝ) (x : State) : State :=
  let g := growth p x
  ![-g * x 1, (g - p.loss) * x 1, v - (p.decay + g) * x 2,
    p.a * x 2 - (p.b + g) * x 3 - removal p d (x 3)]

def rhs (p : Plant) (d : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (x : State) : State :=
  field p (d t) (u t (x 3)) x

/-- Integral equations allow jumps in the forcing, with no derivative required at a jump. -/
structure IntegralSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (x₀ : E) (x : ℝ → E) : Prop where
  cont : ContinuousOn x horizon
  integrable : IntervalIntegrable (fun t => F t (x t)) volume 0 25
  eqn : ∀ t ∈ horizon, x t = x₀ + ∫ s in (0 : ℝ)..t, F s (x s)

def Demand (d : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable d (volume.restrict horizon) ∧
  ∀ t ∈ horizon, d t ∈ Icc 0 (101 / 100)

def Schedule (v : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable v (volume.restrict horizon) ∧
  ∀ t ∈ horizon, v t ∈ Icc 0 (72 / 5)

def fixed (v : ℝ → ℝ) (t _m : ℝ) : ℝ := v t

/-- A continuous feedback using just M, constant outside the transition interval. -/
def regulator (_t m : ℝ) : ℝ :=
  max (41 / 5) (min (72 / 5) (72 / 5 - 155 / 2 * (m - 24 / 25)))

/-- Includes fixed schedules and the feedback rule. -/
structure Policy (u : ℝ → ℝ → ℝ) : Prop where
  meas : ∀ m : ℝ → ℝ, ContinuousOn m horizon →
    AEStronglyMeasurable (fun t => u t (m t)) (volume.restrict horizon)
  bound : ∀ t ∈ horizon, ∀ m, u t m ∈ Icc 0 (72 / 5)
  lip : ∃ L : ℝ≥0, ∀ t ∈ horizon, LipschitzWith L (u t)

/-- Auxiliary bounds for proving existence. They are derived for solutions. -/
def cap : State := ![101 / 100, 2, 2, 3]
def Physical (x : State) : Prop := ∀ i, x i ∈ Icc 0 (cap i)
def clip (x : State) : State := fun i => max 0 (min (cap i) (x i))
def clipped (p : Plant) (d : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (x : State) : State :=
  rhs p d u t (clip x)

def Band (x : ℝ → State) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, x t 3 ∈ Icc (4 / 5) (6 / 5)

def load (α τ : ℝ) (bit : Bool) (t : ℝ) : ℝ :=
  if bit && decide (τ ≤ t) then α else 0

theorem clip_physical (x : State) : Physical (clip x) := by
  intro i
  exact ⟨le_max_left _ _, max_le (by fin_cases i <;> norm_num [cap]) (min_le_left _ _)⟩

theorem clip_eq {x : State} (h : Physical x) : clip x = x := by
  funext i
  simp only [clip, min_eq_right (h i).2, max_eq_right (h i).1]

theorem growth_bounds (p : Plant) {x : State} (h : Physical x) :
    growth p x ∈ Icc 0 (13 / 250) := by
  have he := Real.rpow_nonneg (h 2).1 p.power
  have hc := Real.rpow_pos_of_pos (by linarith [p.hscale.1] : 0 < p.scale) p.power
  have ha := mul_nonneg (by linarith [p.hrate.1] : 0 ≤ p.rate) (h 0).1
  have hb : p.burden * (x 2) ^ p.power / (p.scale ^ p.power + (x 2) ^ p.power) ∈
      Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg (by linarith [p.hburden.1]) he) (by linarith),
      (div_le_iff₀ (by linarith : 0 < p.scale ^ p.power + (x 2) ^ p.power)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_right p.hburden.2 he])⟩
  have hs : x 0 ≤ 101 / 100 := (h 0).2
  exact ⟨mul_nonneg ha (by linarith [hb.2]),
    (mul_le_of_le_one_right ha (sub_le_self _ hb.1)).trans
      ((mul_le_mul p.hrate.2 hs (h 0).1 (by norm_num)).trans (by norm_num))⟩

theorem removal_bounds (p : Plant) {d m : ℝ} (hd : d ∈ Icc 0 (101 / 100)) (hm : 0 ≤ m) :
    removal p d m ∈ Icc 0 (101 / 100 * m) := by
  have hk := mul_nonneg p.hk.1 hm
  have h := mul_nonneg hd.1 hm
  exact ⟨div_nonneg h (by linarith),
    (div_le_self h (by linarith)).trans (mul_le_mul_of_nonneg_right hd.2 hm)⟩

end
end MissingBit
