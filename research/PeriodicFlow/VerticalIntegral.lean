import PeriodicFlow.VerticalEnergy

/-! A bound on the fourth-order norm integrated to any finite time.
The terminal energy and unused residual allowance can both be discarded. -/
noncomputable section
namespace PeriodicFlow
open Real Set MeasureTheory

def verticalBudget (a : ℝ) (n : ℕ) (R : ℝ) :=
  2 * (1+(n:ℝ)^2)^2 * ((8*a+1)*(1/a^2)^2 + verticalPrice a n R)

private theorem young_rate {a R t : ℝ} {n : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hr : ∀ k : ℤ, |lastAction a n k t| ≤ R * exp (-t)) (b : ℝ) :
    let A := 2 * (1+(n:ℝ)^2)^2
    A * (exp t * (verticalEnergy a n t + verticalSlope a n t)) +
      2*b * verticalNorm a n 4 t - (A * verticalPrice a n R + b^2)*exp (-t) ≤ 0 := by
  intro A
  have cmp : 2*b*verticalNorm a n 4 t ≤ exp t * (verticalNorm a n 4 t)^2 +
      b^2 * exp (-t) := by
    have pay := mul_nonneg (exp_pos t).le (sq_nonneg (verticalNorm a n 4 t - b*exp (-t)))
    rw [exp_neg] at pay ⊢
    field_simp at pay ⊢
    linarith only [pay]
  have growth := mul_le_mul_of_nonneg_left (verticalNorm_fourth a n t) (exp_pos t).le
  have pay := mul_le_mul_of_nonneg_left (vertical_energy_rate ha ht hr)
    (show 0 ≤ A * exp t by unfold A; positivity)
  have exp_eq : exp t * exp (-t) ^ 2 = exp (-t) := by
    rw [sq,← mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]
  have paid := congrArg (fun x => A*verticalPrice a n R*x) exp_eq
  unfold A at *
  linarith only [cmp,growth,pay,paid]

theorem vertical_integral {a R T b : ℝ} {n : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ T)
    (hr : ∀ t : ℝ, 0 ≤ t → ∀ k : ℤ, |lastAction a n k t| ≤ R * exp (-t))
    (hb : 0 < b) (budget : verticalBudget a n R ≤ b^2) :
    (∫ t in (0:ℝ)..T, verticalNorm a n 4 t) ≤ b := by
  let A := 2 * (1+(n:ℝ)^2)^2
  let C := A * verticalPrice a n R + b^2
  let F (t : ℝ) := A * (exp t * verticalEnergy a n t) +
    2*b * (∫ s in (0:ℝ)..t, verticalNorm a n 4 s) + C * exp (-t)
  let d (t : ℝ) := A * (exp t * (verticalEnergy a n t + verticalSlope a n t)) +
    2*b * verticalNorm a n 4 t - C * exp (-t)
  have deriv (t : ℝ) : HasDerivAt F (d t) t := by
    have cont := verticalNorm_cont a n 4
    have hi := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 t)
      cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
    have he := ((hasDerivAt_id' t).neg.exp).const_mul C
    have de := ((Real.hasDerivAt_exp t).mul (vertical_deriv a n t)).const_mul A
    convert (de.fun_add (hi.const_mul (2*b))).fun_add he using 1
    simp only [d,Pi.neg_apply]
    ring
  have dec : AntitoneOn F (Ici 0) := by
    have cf : Continuous F :=
      continuous_iff_continuousAt.mpr fun t => (deriv t).continuousAt
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) cf.continuousOn
      (fun t _ => (deriv t).hasDerivWithinAt) ?_
    intro t h
    have p : 0 ≤ t := interior_subset h
    exact young_rate ha p (hr t p) b
  have step := dec (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [F,neg_zero,exp_zero,mul_one,one_mul,intervalIntegral.integral_same,mul_zero,
    add_zero,vertical_initial] at step
  have pos : 0 ≤ verticalEnergy a n T :=
    Finset.sum_nonneg fun k _ => by unfold verticalWeight bandRate; positivity
  have unused : 0 ≤ A * (exp T * verticalEnergy a n T) := by unfold A; positivity
  have rem : 0 ≤ C * exp (-T) := by unfold C A verticalPrice; positivity
  apply (mul_le_mul_iff_right₀ hb).mp
  unfold C at step
  change A * ((8*a+1)*(1/a^2)^2 + verticalPrice a n R) ≤ b^2 at budget
  linarith only [unused,rem,step,budget]

end PeriodicFlow
