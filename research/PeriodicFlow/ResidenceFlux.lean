import PeriodicFlow.TransitGrowth

/-! Split the exact Galerkin enstrophy derivative into the signed projected
transfer and the nonnegative viscous term. Only retained modes are paired
with the acceleration. -/
noncomputable section
namespace PeriodicFlow
open Set

variable {N T s : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

def residenceTransfer (N : ℝ) (z : ℝ → Spectrum) (r : ℝ) :=
  let v := velocity frequency (z r)
  let F := velocity frequency (flux refDirection v)
  ∑ k ∈ (log_finite N).toFinset, frequency k ^ 2 * inner ℝ (v k) (F k)

def residenceViscosity (N : ℝ) (z : ℝ → Spectrum) (r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset, frequency k ^ 4 * ‖velocity frequency (z r) k‖ ^ 2

theorem residence_deriv (cut : LogCut N T Z z g) (hs : s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (viscRate N z)
      (2 * (residenceTransfer N z s - residenceViscosity N z s)) s := by
  convert transit_raw_deriv cut hs using 1
  unfold residenceTransfer residenceViscosity
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
  ring

theorem residence_cont (cut : LogCut N T Z z g) :
    ContinuousOn (fun r => residenceTransfer N z r - residenceViscosity N z r) (Icc 0 T) := by
  have force := cut.path.vel.accel refDirection ref_direction_unit
  apply ContinuousOn.sub
  · exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
      ((cut.path.vel.cont k).inner ((force.cont k).const_smul (frequency k)))
  exact continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul ((cut.path.vel.cont k).norm.pow 2)

end PeriodicFlow
