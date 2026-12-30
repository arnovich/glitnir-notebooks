import PeriodicFlow.TrimmedKernel

/-! Sum the signed transfers before integrating over each prefix. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def triNetPower (N : ℝ) (z : ℝ → Spectrum) (A r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    ∑ q ∈ (log_finite N).toFinset with frequency q ^ 2 < frequency k ^ 2,
      triTerm 0 (Real.sqrt (Real.sqrt (A / frequency k ^ 2))) (velocity frequency (z r)) k q

/-- Signed work can cancel over time within each prefix. -/
def triPrefixRate (N : ℝ) (z : ℝ → Spectrum) (A r : ℝ) :=
  (2 * triNetPower N z A r - residenceViscosity N z r) / (1 + viscRate N z r)

def triPrefix (N : ℝ) (z : ℝ → Spectrum) (A t : ℝ) :=
  ∫ r in (0:ℝ)..t, triPrefixRate N z A r

variable {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem tri_prefix_cont (cut : LogCut N T Z z g) (A : ℝ) :
    ContinuousOn (triPrefixRate N z A) (Icc 0 T) := by
  have work : ContinuousOn (triNetPower N z A) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ =>
      tri_term_cont cut 0 _ k q
  have visc : ContinuousOn (residenceViscosity N z) (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((cut.path.vel.cont k).norm.pow 2)
  exact ((continuousOn_const.mul work).sub visc).div
    (continuousOn_const.add (visc_rate_cont cut))
    (fun r _ => (add_pos_of_pos_of_nonneg zero_lt_one (visc_rate_nonneg N z r)).ne')

end PeriodicFlow
