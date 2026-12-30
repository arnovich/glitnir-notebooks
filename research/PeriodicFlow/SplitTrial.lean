import PeriodicFlow.SupportBound

/-! Pass the error at the split time to the same trial on a translated time axis.
The second comparison starts with the *actual* solution at the join. -/
noncomputable section
namespace PeriodicFlow
open Set

theorem FiniteTrial.translate {S : Finset RefGrid} {z g : ℝ → Spectrum}
    (trial : FiniteTrial S z g) (h : ℝ) :
    FiniteTrial S (fun s => z (h+s)) (fun s => g (h+s)) := by
  refine ⟨fun s => trial.support (h+s), fun s => trial.source (h+s),
    fun k => (trial.continuous k).comp (continuous_const.add continuous_id),
    fun k => (trial.forcing k).comp (continuous_const.add continuous_id), ?_⟩
  intro k s
  simpa only [Function.comp_def, one_smul] using
    (trial.eqn k (h+s)).scomp s ((hasDerivAt_id' s).const_add h)

end PeriodicFlow
