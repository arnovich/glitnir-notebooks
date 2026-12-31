import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact Fourier recursion for the vertical velocity transported by one sine shear.
The two conjugate y-frequencies are combined. On y-frequency +1 each physical
coefficient is -i/2 times the signed real coefficient below. -/
noncomputable section
namespace PeriodicFlow
open Real MeasureTheory Set

def bandRate (k : ℤ) := 1 + (k:ℝ)^2

/-- All walks ending at the same mode have the same sign at a fixed order. -/
def walkSign (n : ℕ) (k : ℤ) : ℝ :=
  if ((n:ℤ)+k)%4 < 2 then 1 else -1

def walkStep (a : ℝ) (f : ℤ → ℝ → ℝ) (k : ℤ) (t : ℝ) :=
  a/2 * exp (-t) * (f (k+1) t + f (k-1) t)

def walk (a : ℝ) : ℕ → ℤ → ℝ → ℝ
  | 0, k, t => if k = 0 then 1/a^2 * exp (-t) else 0
  | n+1, k, t => exp (-bandRate k*t) *
    ∫ s in (0:ℝ)..t, exp (bandRate k*s) * walkStep a (walk a n) k s

def signedTerm (a : ℝ) (n : ℕ) (k : ℤ) (t : ℝ) := walkSign n k * walk a n k t

def shearSum (a : ℝ) (n : ℕ) (k : ℤ) (t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), signedTerm a j k t

def shearAction (a : ℝ) (u : ℤ → ℝ → ℝ) (k : ℤ) (t : ℝ) :=
  a/2 * exp (-t) * (u (k+1) t - u (k-1) t)

def lastAction (a : ℝ) (n : ℕ) := shearAction a (signedTerm a n)

theorem walk_cont (a : ℝ) (n : ℕ) (k : ℤ) : Continuous (walk a n k) := by
  induction n generalizing k with
  | zero =>
    simp only [show walk a 0 k = fun t => if k = 0 then 1/a^2 * exp (-t) else 0 by
      funext t; rw [walk]]
    split <;> fun_prop
  | succ n ih =>
    have h : Continuous (fun t => exp (bandRate k*t) * walkStep a (walk a n) k t) := by
      unfold walkStep
      have := ih (k+1)
      have := ih (k-1)
      fun_prop
    have hc : Continuous (fun t => ∫ s in (0:ℝ)..t,
        exp (bandRate k*s) * walkStep a (walk a n) k s) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
        h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt
    rw [show walk a (n+1) k = fun t => exp (-bandRate k*t) *
        ∫ s in (0:ℝ)..t, exp (bandRate k*s) * walkStep a (walk a n) k s by
          funext t; rw [walk]]
    exact
      (show Continuous (fun t : ℝ => exp (-bandRate k*t)) by fun_prop).mul hc

theorem walk_initial (a : ℝ) (n : ℕ) (k : ℤ) : walk a (n+1) k 0 = 0 := by
  simp [walk]

theorem walk_support (a : ℝ) (n : ℕ) (k : ℤ) (hk : (n:ℤ) < |k|) (t : ℝ) :
    walk a n k t = 0 := by
  induction n generalizing t k with
  | zero =>
    have : k ≠ 0 := by rintro rfl; simp at hk
    simp [walk, this]
  | succ n ih =>
    rw [lt_abs] at hk
    have h₁ := ih (k+1) (by rw [lt_abs]; omega)
    have h₂ := ih (k-1) (by rw [lt_abs]; omega)
    simp [walk, walkStep, h₁, h₂]

theorem walk_deriv (a : ℝ) (n : ℕ) (k : ℤ) (t : ℝ) :
    HasDerivAt (walk a (n+1) k)
      (walkStep a (walk a n) k t - bandRate k * walk a (n+1) k t) t := by
  have h : Continuous (fun s => exp (bandRate k*s) * walkStep a (walk a n) k s) := by
    unfold walkStep
    have h₁ := walk_cont a n (k+1)
    have h₂ := walk_cont a n (k-1)
    fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have he := ((hasDerivAt_id' t).const_mul (-bandRate k)).exp
  rw [show walk a (n+1) k = fun u => exp (-bandRate k*u) *
      ∫ s in (0:ℝ)..u, exp (bandRate k*s) * walkStep a (walk a n) k s by
        funext u; rw [walk]]
  convert he.mul hi using 1
  have heq : exp (-bandRate k*t) * exp (bandRate k*t) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  linear_combination -walkStep a (walk a n) k t * heq

theorem walk_action (a : ℝ) (n : ℕ) (k : ℤ) (t : ℝ) :
    lastAction a n k t = walkSign (n+1) k * walkStep a (walk a n) k t := by
  have hp : walkSign n (k+1) = walkSign (n+1) k := by
    unfold walkSign
    split_ifs <;> first | rfl | omega
  have hm : walkSign n (k-1) = -walkSign (n+1) k := by
    unfold walkSign
    split_ifs <;> first | norm_num; done | omega
  simp only [lastAction,shearAction,signedTerm,hp,hm,walkStep]
  ring

theorem shear_sum_initial (a : ℝ) (n : ℕ) (k : ℤ) :
    shearSum a n k 0 = if k = 0 then 1/a^2 else 0 := by
  induction n with
  | zero =>
    by_cases h : k = 0
    · simp [shearSum, signedTerm, walk, h, walkSign]
    simp [shearSum, signedTerm, walk, h]
  | succ n ih =>
    unfold shearSum at *
    rw [Finset.sum_range_succ, ih]
    simp [signedTerm, walk_initial]

theorem shear_sum_deriv (a : ℝ) (n : ℕ) (k : ℤ) (t : ℝ) :
    HasDerivAt (shearSum a n k)
      (shearAction a (shearSum a n) k t - lastAction a n k t -
        bandRate k * shearSum a n k t) t := by
  induction n with
  | zero =>
    have h0 : shearSum a 0 = signedTerm a 0 := by funext l s; simp [shearSum]
    rw [h0,lastAction,sub_self]
    by_cases h : k = 0
    · subst k
      have h' := (((hasDerivAt_id' t).neg.exp).const_mul (1/a^2))
      simpa [show signedTerm a 0 0 = fun u => 1/a^2 * exp (-u) by
        funext u; simp [signedTerm,walk,walkSign],bandRate] using h'
    have hz : signedTerm a 0 k = fun _ => 0 := by funext u; simp [signedTerm,walk,h]
    simp only [hz,mul_zero,sub_zero]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have h : shearSum a (n+1) = shearSum a n + signedTerm a (n+1) := by
      funext l s
      simp only [shearSum, Pi.add_apply, Finset.sum_range_succ _ (n+1)]
    rw [h]
    convert ih.add ((walk_deriv a n k t).const_mul (walkSign (n+1) k)) using 1
    · rfl
    rw [walk_action a n]
    simp only [lastAction, shearAction, Pi.add_apply, signedTerm]
    ring

end PeriodicFlow
