import PeriodicFlow.Evolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Restart an evolution at a later time to compare it with the next
interpolating segment. Derivatives at the knots are unnecessary. -/
namespace PeriodicFlow
open Set
variable {G E : Type*} [NormedAddCommGroup E] {a T : ℝ} {u : ℝ → G → E}

theorem Regular.translate (hu : Regular (a + T) u) (ha : 0 ≤ a) :
    Regular T (fun s => u (a + s)) := by
  have maps : MapsTo (fun s => a + s) (Icc 0 T) (Icc 0 (a + T)) := fun _ hs =>
    ⟨add_nonneg ha hs.1, add_le_add_right hs.2 _⟩
  obtain ⟨f, hf, sum, bound⟩ := hu.dom
  exact ⟨fun k => (hu.cont k).comp (continuous_const.add continuous_id).continuousOn maps,
    f, hf, sum, fun _ hs => bound _ (maps hs)⟩

variable [AddCommGroup G] [DecidableEq G] [InnerProductSpace ℂ E] {n : G → E} {r : G → ℝ}

theorem Evolution.translate (hu : Evolution n r (a + T) u) (ha : 0 ≤ a) :
    Evolution n r T (fun s => u (a + s)) := by
  refine ⟨hu.reg.translate ha, hu.vel.translate ha, hu.lap.translate ha,
    ?_, hu.velLap.translate ha, hu.velFlux.translate ha⟩
  intro k s hs
  have hs' : a + s ∈ Ioo (0 : ℝ) (a + T) :=
    ⟨add_pos_of_nonneg_of_pos ha hs.1, add_lt_add_right hs.2 _⟩
  simpa only [Function.comp_def, one_smul] using
    (hu.eqn k _ hs').scomp s ((hasDerivAt_id' s).const_add a)

end PeriodicFlow
