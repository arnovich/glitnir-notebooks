import PeriodicFlow.FullEnergy
import PeriodicFlow.WalkEstimates
import PeriodicFlow.ResidualCuts

/-! The velocity and the entire residual on the two conjugate bands.
For positive a, the shear contributes a exp(-t). The vertical frequencies
are disjoint from it, so their masses add exactly. -/
noncomputable section
namespace PeriodicFlow
open Real MeasureTheory

def fullMass (a : ℝ) (n : ℕ) (t : ℝ) :=
  a * exp (-t) + ∑ k ∈ bandKeys n, |shearSum a n k t|

def fullDefect (a : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ bandKeys (n+1), |lastAction a n k t| / Real.sqrt (1 + (k:ℝ)^2)

def fullLoss (a : ℝ) (n : ℕ) (t : ℝ) := ∫ s in (0:ℝ)..t, fullDefect a n s

def fullCost (a : ℝ) (n : ℕ) (t : ℝ) := ∫ s in (0:ℝ)..t, (fullMass a n s)^2 / 2

def FullPass (a : ℝ) (n : ℕ) := ResidualCuts (fullLoss a n) (fullCost a n) 0 0

theorem full_mass_cont (a : ℝ) (n : ℕ) : Continuous (fullMass a n) := by
  have h : Continuous (fun t => ∑ k ∈ bandKeys n, |shearSum a n k t|) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact Continuous.abs (continuous_iff_continuousAt.2 fun t =>
      (shear_sum_deriv a n i t).continuousAt)
  exact (show Continuous (fun t : ℝ => a * exp (-t)) by fun_prop).add h

theorem full_defect_cont (a : ℝ) (n : ℕ) : Continuous (fullDefect a n) := by
  unfold fullDefect
  refine continuous_finsetSum _ fun i _ => ?_
  have h₁ := walk_cont a n (i+1)
  have h₂ := walk_cont a n (i-1)
  unfold lastAction shearAction signedTerm
  exact Continuous.div_const (Continuous.abs (by fun_prop)) _

theorem residual_off_band (a : ℝ) (n : ℕ) (k : ℤ) (hk : k ∉ bandKeys (n+1)) (t : ℝ) :
    lastAction a n k t = 0 := by
  rw [bandKeys, Finset.mem_Icc] at hk
  rw [walk_action, walkStep, walk_support a n (k+1) (by rw [lt_abs]; omega),
    walk_support a n (k-1) (by rw [lt_abs]; omega)]
  ring

end PeriodicFlow
