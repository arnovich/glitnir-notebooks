import PeriodicFlow.SplitTrial

/-! A finite sequence of cuts followed by a uniform tail estimate.
At each cut the continuation starts with the actual endpoint of the
segment, which need only lie in the prescribed ball around the trial. -/
noncomputable section
namespace PeriodicFlow
open Set

inductive TrialChain (S : Finset RefGrid) (z g : ℝ → Spectrum) : ℝ → ℝ → Prop where
  | last {a x C D : ℝ}
      (cost : ∀ t, a ≤ t → (∫ s in a..t, mass (velocity frequency (z s)) ^ 2 / 2) ≤ C)
      (loss : ∀ t, a ≤ t → (∫ s in a..t, mass (residualDefect (z s) (g s))) ≤ D)
      (pass : (x+D) * Real.exp C < 1) : TrialChain S z g a x
  | step {a b x y C D : ℝ}
      (rest : TrialChain S z g b y) (hab : a < b)
      (cost : (∫ s in a..b, mass (velocity frequency (z s)) ^ 2 / 2) ≤ C)
      (loss : (∫ s in a..b, mass (residualDefect (z s) (g s))) ≤ D)
      (guard : (x+D) * Real.exp C ≤ y) (small : y < 1) : TrialChain S z g a x

def RegularBall (A : Spectrum) (x : ℝ) : Prop :=
  ∀ U : Spectrum, PhysicalData U → mass (inverseWeight U - A) ≤ x → NoBlowup (field U)

variable {S : Finset RefGrid} {z g : ℝ → Spectrum} {a b x y C D : ℝ} {U A : Spectrum}

private theorem chain_segment (trial : FiniteTrial S z g)
    (rapid : Rapid frequency U) (near : mass (U - z a) ≤ x) (hab : a ≤ b)
    (cost : (∫ s in a..b, mass (velocity frequency (z s)) ^ 2 / 2) ≤ C)
    (loss : (∫ s in a..b, mass (residualDefect (z s) (g s))) ≤ D)
    (pass : (x+D) * Real.exp C < 1) :
    ∃ u, Segment refDirection frequency (b-a) u ∧ u 0 = U ∧
      mass (u (b-a) - z b) ≤ (x+D) * Real.exp C := by
  have shift := trial.translate a
  have cost' : trialCost S (fun s => z (a+s)) (b-a) ≤ C := by
    rw [shift.cost_eq, intervalIntegral.integral_comp_add_left
      (fun s => mass (velocity frequency (z s)) ^ 2 / 2) a, add_zero, add_sub_cancel]
    exact cost
  have loss' : trialLoss S (fun s => z (a+s)) (fun s => g (a+s)) (b-a) ≤ D := by
    rw [shift.loss_eq, intervalIntegral.integral_comp_add_left
      (fun s => mass (residualDefect (z s) (g s))) a, add_zero, add_sub_cancel]
    exact loss
  obtain ⟨u, seg, start, bound⟩ := shift.exists_segment rapid (sub_nonneg.mpr hab)
    (by rwa [add_zero]) cost' loss' pass
  have last := bound (b-a) (right_mem_Icc.mpr (sub_nonneg.mpr hab))
  rw [add_sub_cancel] at last
  exact ⟨u, seg, start, last⟩

theorem TrialChain.paths (chain : TrialChain S z g a x) (trial : FiniteTrial S z g) :
    ∀ U : Spectrum, Rapid frequency U → mass (U - z a) ≤ x →
      ∀ T : ℝ, 0 ≤ T → ∃ u, Segment refDirection frequency T u ∧ u 0 = U := by
  induction chain with
  | @last a x C D cost loss pass =>
    intro U rapid near T ht
    have hab := le_add_of_nonneg_right (a := a) ht
    obtain ⟨u, seg, start, _⟩ := chain_segment trial rapid near hab
      (cost _ hab) (loss _ hab) pass
    rw [add_sub_cancel_left] at seg
    exact ⟨u, seg, start⟩
  | @step a b x y C D _ hab cost loss advance small ih =>
    intro U rapid near T _
    obtain ⟨u, seg, start, last⟩ := chain_segment trial rapid near hab.le cost loss
      (advance.trans_lt small)
    rcases le_or_gt T (b-a) with short | long
    · exact ⟨u, seg.restrict short, start⟩
    have dur := sub_pos.mpr hab
    have edge := seg.smooth.atTime frequency_nonneg (b-a) (right_mem_Icc.mpr dur.le)
    have pos := sub_pos.mpr long
    obtain ⟨v, tail, init⟩ := ih _ edge (last.trans advance) _ pos.le
    obtain ⟨w, whole, first⟩ := glue_segments ref_direction_unit dur pos seg tail init.symm
    rw [add_sub_cancel] at whole
    exact ⟨w, whole, first.trans start⟩

theorem chain_root (trial : FiniteTrial S z g) (chain : TrialChain S z g 0 x) :
    RegularBall (z 0) x := by
  intro U data init
  have normed : PhysicalData (inverseWeight U) :=
    inverse_data (x := mass (inverseWeight U))
      ⟨data.rapid, data.real, data.div, data.mean, le_rfl⟩
  obtain ⟨v, hv⟩ := class_from_segments data (chain.paths trial _ normed.rapid init)
  obtain ⟨w, q, sol, _⟩ := terminal_solution data hv
  exact ⟨w, q, sol⟩

theorem RegularBall.regular (cert : RegularBall A x) (data : PhysicalData U)
    (init : mass (inverseWeight U - A) ≤ x) : NoBlowup (field U) := by
  exact cert U data init

end PeriodicFlow
