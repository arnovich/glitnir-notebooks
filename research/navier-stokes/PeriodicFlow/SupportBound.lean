import PeriodicFlow.FiniteSupport
import PeriodicFlow.ResidualExistence

/-! The budgets use only the retained modes and their pair sums.
The solution constructed from them still obeys the full equation. -/
noncomputable section
namespace PeriodicFlow
open Set

def trialCost (S : Finset RefGrid) (z : ℝ → Spectrum) (T : ℝ) :=
  ∫ t in (0:ℝ)..T, (∑ k ∈ S, ‖velocity frequency (z t) k‖)^2 / 2

def trialLoss (S : Finset RefGrid) (z g : ℝ → Spectrum) (T : ℝ) :=
  ∫ t in (0:ℝ)..T, ∑ k ∈ sumSupport S, ‖residualDefect (z t) (g t) k‖

variable {S : Finset RefGrid} {z g : ℝ → Spectrum} {T x C D : ℝ} {a : Spectrum}

theorem FiniteTrial.cost_eq (hz : FiniteTrial S z g) (T : ℝ) :
    trialCost S z T = ∫ s in (0:ℝ)..T, mass (velocity frequency (z s)) ^ 2 / 2 := by
  simp_rw [trialCost, hz.size]

theorem FiniteTrial.loss_eq (hz : FiniteTrial S z g) (T : ℝ) :
    trialLoss S z g T = ∫ s in (0:ℝ)..T, mass (residualDefect (z s) (g s)) := by
  simp_rw [trialLoss, hz.defect]

theorem FiniteTrial.exists_segment (hz : FiniteTrial S z g) (ha : Rapid frequency a) (ht : 0 ≤ T)
    (init : mass (a - z 0) ≤ x) (cost : trialCost S z T ≤ C)
    (loss : trialLoss S z g T ≤ D) (ok : (x+D)*Real.exp C < 1) :
    ∃ u, Segment refDirection frequency T u ∧ u 0 = a ∧
      ∀ t ∈ Icc (0:ℝ) T, mass (u t - z t) ≤ (x+D)*Real.exp C := by
  rw [hz.cost_eq] at cost
  rw [hz.loss_eq] at loss
  exact residual_exists ha ht (hz.path T) init cost loss ok

theorem FiniteTrial.global_regular (hz : FiniteTrial S z g) (ha : PhysicalData a)
    (init : mass (inverseWeight a - z 0) ≤ x)
    (cost : ∀ t : ℝ, 0 ≤ t → trialCost S z t ≤ C)
    (loss : ∀ t : ℝ, 0 ≤ t → trialLoss S z g t ≤ D)
    (ok : (x+D)*Real.exp C < 1) : NoBlowup (field a) := by
  have data := inverse_data (w := a) (x := mass (inverseWeight a))
    ⟨ha.rapid, ha.real, ha.div, ha.mean, le_rfl⟩
  have finite (T : ℝ) (ht : 0 ≤ T) :
      ∃ u, Segment refDirection frequency T u ∧ u 0 = inverseWeight a := by
    obtain ⟨u,seg,start,_⟩ := hz.exists_segment data.rapid ht init (cost T ht) (loss T ht) ok
    exact ⟨u,seg,start⟩
  obtain ⟨u,hu⟩ := class_from_segments ha finite
  obtain ⟨v,p,sol,_⟩ := terminal_solution ha hu
  exact ⟨v,p,sol⟩

end PeriodicFlow
