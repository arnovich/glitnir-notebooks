import Tilt.Match

/-! # From the matched orbit to physical controls

The measured drives are C−E and C+E. The two rates M and N convert
the shifted coordinates to physical amplitudes on every finite
window. The full pulse areas are upper bounds for the truncated
experiments. -/
namespace Chain.Tilt
open Set Filter Topology
noncomputable section

def pumpDrive (w : Path) (t : ℝ) : ℝ := p (w t)
def stokesDrive (w : Path) (t : ℝ) : ℝ := s (w t)

def reference (g M N : ℝ) (w : Path) : Amplitudes :=
  ⟨fun t => (U (w t)+g)/M, fun t => p (w t)/M,
    fun t => s (w t)/N, fun t => (V (w t)-g)/N⟩

variable {g K P S d e l r M N : ℝ} {w : Path}

namespace Fit
variable (h : Fit g K P S d e w)
include h

theorem conversion :
    ∃ M N : ℝ, 0 < M ∧ 0 < N ∧ M = P+2*g ∧
    (2-d)*N = K*M ∧ (2+d)*M = K*N ∧ (S/N)^2 = P*S/((P+2*g)*(S+2*g)) := by
  let M := P+2*g
  have hp := h.hp
  have hs := h.hs
  have hg := h.hg
  have hk := h.kpos
  have hd := h.dpos
  have hm : 0 < M := by unfold M; positivity
  have a : (2-d)*(2+d) = K^2 := by linarith only [h.link]
  refine ⟨M,(2+d)*M/K,hm,by positivity,rfl,?_,(mul_div_cancel₀ _ hk.ne').symm,?_⟩
  · field_simp
    linear_combination a
  · unfold M
    field_simp
    linear_combination S*(S+2*g)*h.link + (2+d)*h.relation

theorem drives : Continuous (pumpDrive w) ∧ Continuous (stokesDrive w) := by
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun t => (h.ode t).continuousAt
  have a := (continuous_apply 2).comp hc
  have b := (continuous_apply 3).comp hc
  exact ⟨a.sub b,a.add b⟩

theorem pump_rate (t : ℝ) :
    HasDerivAt (pumpDrive w) (U (w t)*p (w t)-(2-d)*s (w t)) t := by
  refine ((h.rates t 2).sub (h.rates t 3)).congr_deriv ?_
  simp [U,p,s,field]
  ring

theorem stokes_rate (t : ℝ) :
    HasDerivAt (stokesDrive w) ((2+d)*p (w t)-V (w t)*s (w t)) t := by
  refine ((h.rates t 2).add (h.rates t 3)).congr_deriv ?_
  simp [V,p,s,field]
  ring

theorem reference_motion (hm : 0 < M) (hn : 0 < N)
    (a : (2-d)*N = K*M) (b : (2+d)*M = K*N) (l r : ℝ) :
    Motion g K (pumpDrive w) (stokesDrive w) l r (reference g M N w) := by
  constructor
  · intro t _
    refine (((h.lower_rate t).add_const g).div_const M).hasDerivWithinAt.congr_deriv ?_
    simp only [reference,pumpDrive]
    ring
  · intro t _
    refine ((h.pump_rate t).div_const M).hasDerivWithinAt.congr_deriv ?_
    simp only [reference,pumpDrive]
    field_simp
    linear_combination -(s (w t))*a
  · intro t _
    refine ((h.stokes_rate t).div_const N).hasDerivWithinAt.congr_deriv ?_
    simp only [reference,stokesDrive]
    field_simp
    linear_combination p (w t)*b
  · intro t _
    refine (((h.upper_rate t).sub_const g).div_const N).hasDerivWithinAt.congr_deriv ?_
    simp only [reference,stokesDrive]
    ring

theorem caps (hlr : l ≤ r) :
    fluence (pumpDrive w) l r ≤ P ∧ fluence (stokesDrive w) l r ≤ S := by
  have a : fluence (pumpDrive w) l r = U (w l)-U (w r) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
      (f := fun t => -U (w t)) (fun t _ => (h.lower_rate t).neg.continuousAt.continuousWithinAt)
      (fun t _ => (h.lower_rate t).neg.congr_deriv (neg_neg _))
      ((h.drives.1.pow 2).intervalIntegrable _ _)
    exact H.trans (by ring)
  have b : fluence (stokesDrive w) l r = V (w r)-V (w l) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
      (fun t _ => (h.upper_rate t).continuousAt.continuousWithinAt)
      (fun t _ => h.upper_rate t) ((h.drives.2.pow 2).intervalIntegrable _ _)
  have hl : U (w l) ≤ g+P := by
    have H := (h.reflect.le_high (-l)).trans_eq h.pump
    simpa [U,V,reverse,mirror,sub_eq_add_neg] using H
  have hu : g ≤ V (w l) := by
    have H := h.left.symm.trans_le (h.reflect.low_le (-l))
    simpa [U,V,reverse,mirror] using H
  constructor
  · linarith only [a,hl,h.right,h.low_le r]
  · linarith only [b,hu,h.readout,h.le_high r]

end Fit
end
end Chain.Tilt
