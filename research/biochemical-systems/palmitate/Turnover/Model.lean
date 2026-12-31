module

public import Turnover.Comparison
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Downstream balances for the palmitate model of van den Berg et al.
(doi:10.6084/m9.figshare.27302661.v1). Units are µM and seconds.
The other donor contributions are allowed to vary independently.
-/
@[expose] public section
noncomputable section
namespace Turnover
open Set

/-- Total concentrations of free plus occupied enzymes, from the fixed
one-litre compartment and its initial particle counts. -/
def eB : ℝ := 3011070380000000 / 6691267511111111
def eC : ℝ := 8010500342577362 / 20073802533333333
def growth : ℝ := 0.00059999999999999995
def kB : ℝ := 9.9712864142891426
def ki : ℝ := 1199.8342492832924
def kC : ℝ := 10.053144842632417
def km : ℝ := 0.14927944095789961
def vmax : ℝ := (1338253502222222 / 6691267511111111) * 10

/-- Concentrations of 16-CoA, occupied enzymes, LPA, PA, total PL and
cumulative gross PL synthesis. The two other association intensities
multiply the corresponding free enzyme concentrations. -/
structure State where
  donor : ℝ
  otherB : ℝ
  otherC : ℝ
  b : ℝ
  c : ℝ
  l : Fin 4 → ℝ
  p : Fin 16 → ℝ
  W : ℝ
  G : ℝ

namespace State
variable (x : State)

/-- Nonnegative concentrations and feasible enzyme occupancies. -/
structure Physical : Prop where
  donor : 0 ≤ x.donor
  otherB : 0 ≤ x.otherB
  otherC : 0 ≤ x.otherC
  b : 0 ≤ x.b
  c : 0 ≤ x.c
  b_le : x.b ≤ eB
  c_le : x.c ≤ eC
  l : ∀ i, 0 ≤ x.l i
  p : ∀ i, 0 ≤ x.p i
  W : 0 ≤ x.W

def L := ∑ i, x.l i
def P := ∑ i, x.p i
def assocB := 1000 * x.donor + x.otherB
def assocC := 1004.6157902783951 * 0.05 * x.donor + x.otherC
def netB := x.assocB * (eB - x.b) - 100 * x.b
def netC := x.assocC * (eC - x.c) - 100 * x.c

/-- LPA formation, PA formation and gross PL synthesis respectively.
The denominator in each sum is local to one species. -/
def B := kB * ki / (ki + x.W) * x.b
def C := ∑ i, (kC * x.c) * (x.l i / (km + x.l i))
def J := ∑ i, vmax * (x.p i / (10 + x.p i))

/-- The assigned PL flux, as a concentration rate in the 1 L model. -/
def removal := growth * x.W

theorem L_nonneg (hx : x.Physical) : 0 ≤ x.L :=
  Finset.sum_nonneg fun i _ => hx.l i

theorem P_nonneg (hx : x.Physical) : 0 ≤ x.P :=
  Finset.sum_nonneg fun i _ => hx.p i

end State

/-- Classical aggregate balances on a closed window, with one-sided
derivatives at its ends. There is no assumption on a future output.
These hypotheses do not imply reachability from the stored start. -/
structure Balance (z : ℝ → State) (I : Set ℝ) : Prop where
  physical : ∀ t ∈ I, (z t).Physical
  db : ∀ t ∈ I, HasDerivWithinAt (fun s => (z s).b) ((z t).netB - (z t).B) I t
  dc : ∀ t ∈ I, HasDerivWithinAt (fun s => (z s).c) ((z t).netC - (z t).C) I t
  dL : ∀ t ∈ I, HasDerivWithinAt (fun s => (z s).L) ((z t).B - (z t).C) I t
  dP : ∀ t ∈ I, HasDerivWithinAt (fun s => (z s).P) ((z t).C - (z t).J) I t
  dW : ∀ t ∈ I, HasDerivWithinAt (fun s => (z s).W) ((z t).J - (z t).removal) I t
  dG : ∀ t ∈ I, HasDerivWithinAt (fun s => (z s).G) (z t).J I t

/-- The post-event setting of the fixed donor in the deposited model. -/
def Clamped (z : ℝ → State) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (z t).donor = 5

/-- A composition-free lower estimate obtained by enlarging each denominator. -/
theorem sum_saturation {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    {K V : ℝ} (hK : 0 < K) (hV : 0 ≤ V) :
    V * ((∑ i, p i) / (K + ∑ i, p i)) ≤ ∑ i, V * (p i / (K + p i)) := by
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hp i)
    (add_pos_of_pos_of_nonneg hK (hp i))
    (add_le_add_right (Finset.single_le_sum (fun j _ => hp j) hi) K)) hV

end Turnover
