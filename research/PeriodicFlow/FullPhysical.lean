import PeriodicFlow.BandTrial
import PeriodicFlow.BandMassFormula
import PeriodicFlow.FullTail
import PeriodicFlow.OrderFamily

/-! Any accepted scalar partition lifts to the exact three-dimensional trial.
This applies in particular to the least passing order, even at positive radius. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Set MeasureTheory

def fullSupport (n : ℕ) := ({axisKey 0 1, axisKey 0 (-1)} : Finset RefGrid) ∪ stripKeys (n+1)

def fullPath (a : ℝ) (n : ℕ) := orderPath a (stripTrial a n)

theorem full_trial (a : ℝ) (n : ℕ) :
    FiniteTrial (fullSupport n) (fullPath a n) (stripSource a n) :=
  order_trial_path (strip_finite a n) a

theorem full_cost_exact {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (u v : ℝ) :
    (∫ t in u..v, mass (velocity frequency (fullPath a n t)) ^ 2 / 2) =
      fullCost a n v - fullCost a n u := by
  have hc : Continuous (fun t => (fullMass a n t)^2 / 2) :=
    ((full_mass_cont a n).pow 2).div_const 2
  have eq (t : ℝ) : mass (velocity frequency (fullPath a n t)) = fullMass a n t :=
    strip_total_mass a t ha n
  simp only [eq,fullCost]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u v), add_sub_cancel_left]

theorem full_loss_exact (a : ℝ) (n : ℕ) (u v : ℝ) :
    (∫ t in u..v, mass (residualDefect (fullPath a n t) (stripSource a n t))) =
      fullLoss a n v - fullLoss a n u := by
  have hc := full_defect_cont a n
  have eq (t : ℝ) : mass (residualDefect (fullPath a n t) (stripSource a n t)) =
      fullDefect a n t := by
    rw [fullPath,strip_defect]
    exact strip_mass (n := n+1) (fun j hj => residual_off_band a n j hj t)
  simp only [eq,fullLoss]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u v), add_sub_cancel_left]

private theorem full_step_small {a u y : ℝ} {n : ℕ}
    (pass : ResidualCuts (fullLoss a n) (fullCost a n) u y)
    (hu : 0 ≤ u) (hy : 0 ≤ y) : y < 1 := by
  simpa using pass.prefix (full_loss_mono a n) (full_cost_mono a n) hu hy le_rfl le_rfl

theorem full_chain {a u x : ℝ} {n : ℕ} (ha : 0 ≤ a)
    (cuts : ResidualCuts (fullLoss a n) (fullCost a n) u x) (hu : 0 ≤ u) :
    ∀ w : ℝ, 0 ≤ w → w ≤ x →
      TrialChain (fullSupport n) (fullPath a n) (stripSource a n) u w := by
  induction cuts with
  | @tail u x y good last =>
    intro w hw le
    have cap : ∃ B, ∀ t, 0 ≤ t → fullCost a n t ≤ B :=
      ⟨_,fun _ ht => full_cost_upper ha n ht⟩
    obtain ⟨C,D,hc,hd,pass⟩ := residual_tail hu (hw.trans le) (full_loss_mono a n)
      (full_cost_mono a n) cap last
    refine TrialChain.last (C := C) (D := D) (fun t ht => ?_) (fun t ht => ?_) ?_
    · rw [full_cost_exact ha]
      exact hc t ht
    · rw [full_loss_exact]
      exact hd t ht
    exact (mul_le_mul_of_nonneg_right (by linarith : w+D ≤ x+D)
      (exp_pos _).le).trans_lt (pass.trans_lt good)
  | @cut u v x y ordered advance rest ih =>
    intro w hw le
    rcases ordered.eq_or_lt with rfl | lt
    · exact ih hu w hw (le.trans (by simpa using advance))
    have hv := hu.trans lt.le
    have hy := (mul_nonneg (add_nonneg (hw.trans le)
      (sub_nonneg.mpr (full_loss_mono a n hu hv lt.le))) (exp_pos _).le).trans advance
    exact TrialChain.step (ih hv y hy le_rfl) lt (full_cost_exact ha n u v).le
      (full_loss_exact a n u v).le
      ((mul_le_mul_of_nonneg_right (add_le_add_left le _) (exp_pos _).le).trans advance)
      (full_step_small rest hv hy)

theorem full_contract {a x : ℝ} {n : ℕ} (ha : 0 ≤ a) (hx : 0 ≤ x) (pass : FullAt a x n) :
    RegularBall (axisWave 0 1 1 a + axisWave 1 2 1 (1/a^2)) x := by
  have h := chain_root (full_trial a n) (full_chain ha pass le_rfl x hx le_rfl)
  simpa only [fullPath,orderPath,neg_zero,exp_zero,one_smul,strip_initial] using h

theorem full_minimum_contract : ∀ᶠ a : ℝ in atTop,
    FullAt a (fullRadius a) (minimumOrder (FullAt a (fullRadius a))) ∧
    RegularBall (axisWave 0 1 1 a + axisWave 1 2 1 (1/a^2)) (fullRadius a) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),full_accept_radius 2 (by norm_num)] with a ha upper
  have least := (minimumOrder_spec (P := FullAt a (fullRadius a))
    ⟨_,upper _ (by unfold fullRadius; positivity) le_rfl⟩).1
  exact ⟨least,full_contract ha (by unfold fullRadius; positivity) least⟩

theorem full_physical : ∀ᶠ a : ℝ in atTop,
    ∀ w : Wind, SpatialPerturbation (exp (-(a^2)/4)/2) w →
      NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 (1/a^2) + w) := by
  filter_upwards [full_minimum_contract] with a h
  exact order_ball a (1/a^2) h.2

end PeriodicFlow
