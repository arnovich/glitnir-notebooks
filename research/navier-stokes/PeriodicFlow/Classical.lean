import PeriodicFlow.Physical

/-! Classical comparison solutions are specified entirely in physical coordinates. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped ContDiff

abbrev Wind := Place → RefSpace
abbrev Scalar := Place → ℂ

def periodicField {E : Type*} (v : Place → E) : Prop :=
  ∀ x : Place, ∀ m : RefGrid, v (x + (2 * Real.pi) • (fun j => (m j : ℝ))) = v x

def rhs (v : Wind) (p : Scalar) (x : Place) : RefSpace :=
  laplaceField v x - convection v x - gradField p x

structure Slice (v : Wind) (p : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ v
  pressure : ContDiff ℝ ∞ p
  periodic : periodicField v
  periodicP : periodicField p
  div : ∀ x, divField v x = 0

structure ClassicalFlow (T : ℝ) (v : ℝ → Wind) (p : ℝ → Scalar) : Prop where
  space : ∀ t ∈ Icc (0 : ℝ) T, Slice (v t) (p t)
  cont : ContinuousOn (fun z : ℝ × Place => v z.1 z.2) (Icc 0 T ×ˢ univ)
  dt : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Place, HasDerivAt (fun s => v s x) (rhs (v t) (p t) x) t
  source : ContinuousOn (fun z : ℝ × Place => rhs (v z.1) (p z.1) z.2) (Ioo 0 T ×ˢ univ)

def cell (x : Place) := Icc x (fun j => x j + 2 * Real.pi)

end PeriodicFlow
