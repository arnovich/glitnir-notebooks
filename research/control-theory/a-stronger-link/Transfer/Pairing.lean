import Transfer.Profile

/-! # An adjoint that measures the effect of cutting the tails

Pair the actual experiment with a rescaled copy of the exact profile. Two
matching equations make the derivative vanish. The rescaling keeps the
coefficient of the final output at most one. -/
namespace Chain.Shape
open Set
noncomputable section

variable {g K F : ℝ} (h : Shape g K F)

/-- Relative scale of the two modes to the right of the link. -/
def scale : ℝ := h.A + 2*g*h.q/K

theorem scale_eq (hK : 0 < K) : K*(h.scale-h.A) = 2*g*h.q := by
  unfold scale
  rw [add_sub_cancel_left]
  field_simp

theorem scale_sum (hK : 0 < K) : F = (h.scale+h.A)*K*h.q := by
  linear_combination h.decay - h.q * h.scale_eq hK

theorem scale_pos (hg : 0 < g) (hK : 0 < K) : 0 < h.scale := by
  unfold scale
  have ha := h.positive
  have hq := h.qpos
  positivity

theorem scale_bound (hg : 0 < g) (hK : 0 < K) (hF : 0 < F) :
    h.scale*h.A ≤ 1 := by
  have he : (F+2*g)*(1-h.scale*h.A) = 2*g*(1-h.q^2) := by
    linear_combination h.scale_sum hK + h.scale * h.link - h.q * h.scale_eq hK
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < F+2*g by positivity)
  rw [he]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h.qsmall)

/-- The last coefficient includes a constant so that the terminal readout
has coefficient one in the limiting experiment. -/
def dual (v : Amplitudes) (t : ℝ) : ℝ :=
  h.A * (h.ideal.x t*v.x t + h.ideal.a t*v.a t) +
  h.scale * (h.ideal.b t*v.b t + h.ideal.y t*v.y t) + (1-h.scale*h.A)*v.y t

private theorem cancel (hK : 0 < K) (a b : ℝ) :
    h.A * (-(2*g*h.q*a) - K*(h.q*b+h.A*a)) +
    h.scale * (K*(h.q*b+h.A*a) - 2*g*h.A*b) + (1-h.scale*h.A)*F*b = 0 := by
  linear_combination (h.A*a) * h.scale_eq hK + b * h.scale_sum hK + h.scale*b * h.link

private theorem dual_rate {l r : ℝ} {v : Amplitudes} (hK : 0 < K)
    (hv : Motion g K h.pumpPulse (stokesPulse F) l r v) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (h.dual v) 0 (Icc l r) t := by
  have hs := h.ideal_motion l r
  have h₁ := (hs.input t ht).mul (hv.input t ht)
  have h₂ := (hs.first t ht).mul (hv.first t ht)
  have h₃ := (hs.second t ht).mul (hv.second t ht)
  have h₄ := (hs.output t ht).mul (hv.output t ht)
  refine ((((h₁.add h₂).const_mul h.A).add ((h₃.add h₄).const_mul h.scale)).add
    ((hv.output t ht).const_mul (1-h.scale*h.A))).congr_deriv ?_
  simp only [ideal,stokesPulse]
  linear_combination bell F t * h.cancel hK (v.a t) (v.b t)

/-- The only initial contribution to this pairing is the profile's input amplitude. -/
theorem dual_holds {l r : ℝ} {v : Amplitudes} (hK : 0 < K) (hlr : l ≤ r)
    (hv : Motion g K h.pumpPulse (stokesPulse F) l r v) (init : Prepared v l) :
    h.dual v r = h.A * h.source l := by
  have hd := h.dual_rate hK hv
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    (f := h.dual v) (f' := fun _ => 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    intervalIntegrable_const
  have he : h.dual v r = h.dual v l := sub_eq_zero.mp (by simpa using H.symm)
  obtain ⟨hx,ha,hb,hy⟩ := init
  rw [he]
  simp [dual,ideal,hx,ha,hb,hy]

end
end Chain.Shape
