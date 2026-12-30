import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Five variables and one change of binding capacity

The state coordinates are precursor, unbound output, the two controller pools,
and occupied sites. Each phase has its own one-sided derivative at the switch.
-/

namespace SAIF
open Set
noncomputable section

abbrev State := Fin 5 → ℝ

def alpha : ℝ := 316129 / 100000
def kappa : ℝ := 147261 / 1000000

/-- Precursor supply, defined on the physical domain by a positive denominator. -/
def control (p : State) : ℝ := alpha * kappa / (kappa + p 3)

/-- Net binding rate when the total binding capacity is L. -/
def flux (L : ℝ) (p : State) : ℝ := p 1 * (L - p 4) - p 4

/-- The two phases differ only in the binding capacity. -/
def field (L : ℝ) (p : State) : State :=
  ![control p - p 0, p 0 - p 1 - flux L p,
    2 - 8 * p 2 * p 3 - 3 / 100 * p 2,
    p 1 - 8 * p 2 * p 3 - 3 / 100 * p 3, flux L p - p 4 / 5]

def upper (L : ℝ) : State :=
  ![alpha, alpha + L, 2 / (3 / 100), (alpha + L) / (3 / 100), L]

def physical (L : ℝ) (p : State) : Prop := ∀ i, p i ∈ Icc 0 (upper L i)

/-- Coordinatewise projection onto the physical box for nonnegative capacity. -/
def clip (L : ℝ) (p : State) : State := fun i => max 0 (min (upper L i) (p i))

def solves (L a b : ℝ) (X : ℝ → State) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt X (field L (X t)) (Icc a b) t

/-- Both phases use the same value of X at time τ. -/
structure Run (τ : ℝ) (X : ℝ → State) : Prop where
  start : X 0 = 0
  left : solves 0 0 τ X
  right : solves 2 τ 100 X

theorem kappa_pos : 0 < kappa := by norm_num [kappa]
theorem alpha_pos : 0 < alpha := by norm_num [alpha]

theorem upper_nonneg {L : ℝ} (hL : 0 ≤ L) (i : Fin 5) : 0 ≤ upper L i := by
  fin_cases i <;> norm_num [upper, alpha] <;> linarith

theorem clip_physical {L : ℝ} (hL : 0 ≤ L) (p : State) : physical L (clip L p) :=
  fun i => ⟨le_max_left _ _, max_le (upper_nonneg hL i) (min_le_left _ _)⟩

theorem clip_id {L : ℝ} {p : State} (h : physical L p) : clip L p = p := by
  funext i
  exact (congrArg (max (0 : ℝ)) (min_eq_right (h i).2)).trans (max_eq_right (h i).1)

theorem control_range {p : State} (hp : 0 ≤ p 3) : control p ∈ Icc 0 alpha := by
  have hd : 0 < kappa + p 3 := add_pos_of_pos_of_nonneg kappa_pos hp
  exact ⟨div_nonneg (mul_nonneg alpha_pos.le kappa_pos.le) hd.le,
    (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp) alpha_pos.le)⟩

theorem solves.continuous {L a b : ℝ} {X : ℝ → State} (h : solves L a b X) :
    ContinuousOn X (Icc a b) :=
  fun t ht => (h t ht).continuousWithinAt

end
end SAIF
