import Fast.Limit
import Pair.Sufficient

/-! # A logistic pulse cut before its final tail

Choose a nominal fluence F and stop the pulse at progress ρ.
The actual Stokes fluence is at most ρF, and the total pump cost
has a logarithmic overhead. The two drives can then be exchanged
by time reversal. -/
namespace Chain
open Set MeasureTheory
noncomputable section

variable {g K F l r P S : ℝ}

namespace Contrast

private theorem softplus (F l r : ℝ) :
    (∫ t in l..r, F*ramp F t) =
      Real.log (1+Real.exp (F*r))-Real.log (1+Real.exp (F*l)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.log (1+Real.exp (F*t))) ?_
    ((continuous_const.mul (ramp_cont F)).intervalIntegrable _ _)
  intro t _
  have h := ((((hasDerivAt_id' t).const_mul F).exp).const_add 1).log (by positivity)
  refine h.congr_deriv ?_
  unfold ramp
  ring

theorem cost (h : Shape g K F) (hg : 0 < g) (hf : 0 < F) (hlr : l ≤ r)
    (cap : F^2 ≤ 4*(g^2+K^2)) :
    fluence h.pumpPulse l r ≤ F*ramp F r + critical_slope g K F*Real.log (1+Real.exp (F*r)) := by
  have hc : Continuous (fun t => critical_slope g K F*(F*ramp F t)) :=
    continuous_const.mul (continuous_const.mul (ramp_cont F))
  have a := ((Shape.stokes_cont F).pow 2).intervalIntegrable (μ := volume) l r
  have b := hc.intervalIntegrable (μ := volume) l r
  have cents : 0 ≤ critical_slope g K F := div_nonneg (sub_nonneg.mpr cap) (by positivity)
  have H := intervalIntegral.integral_mono_on hlr
    ((h.pump_cont.pow 2).intervalIntegrable (μ := volume) _ _) (a.add b)
    (fun t _ => (h.extra_power hg hf t).trans_eq (by simp only [Pi.pow_apply]; ring))
  rw [intervalIntegral.integral_add a b,intervalIntegral.integral_const_mul,softplus] at H
  change fluence h.pumpPulse l r ≤ fluence (Shape.stokesPulse F) l r+_ at H
  rw [Shape.stokes_cost] at H
  have log := Real.log_nonneg (show 1 ≤ 1+Real.exp (F*l) by linarith only [Real.exp_pos (F*l)])
  linear_combination H + F*(ramp_pos F l).le + critical_slope g K F*log

private theorem observed (h : Shape g K F) (hg : 0 < g)
    {v : Amplitudes} (hlr : l ≤ r) (iv : Prepared v l)
    (hv : Motion g K h.pumpPulse (Shape.stokesPulse F) l r v)
    {η : ℝ} (hη : 0 < η) (left : 2*ramp F l ≤ η^2) :
    limit g K F*(ramp F r)^2-2*η ≤ (v.y r)^2 := by
  have d := (((h.ideal_motion l r).contracts hv hlr hg.le).trans (h.initial_error iv)).trans left
  have err : (h.A*ramp F r-v.y r)^2 ≤ η^2 := by
    unfold population difference at d
    simp only [Pi.sub_apply] at d
    change (h.ideal.y r-v.y r)^2 ≤ _
    linarith only [d,sq_nonneg (h.ideal.x r-v.x r),sq_nonneg (h.ideal.a r-v.a r),
      sq_nonneg (h.ideal.b r-v.b r)]
  have he : h.A*ramp F r-v.y r ≤ η := by nlinarith only [err,hη]
  have ha : h.A ≤ 1 := le_of_sq_le_sq (by simpa using h.small) zero_le_one
  have hu := (mul_le_of_le_one_left (ramp_pos F r).le ha).trans (ramp_lt_one F r).le
  have hp := h.positive
  have hr := ramp_pos F r
  rw [← h.target,← mul_pow]
  linear_combination 2*(h.A*ramp F r)*he + 2*η*hu + sq_nonneg (h.A*ramp F r-v.y r)

end Contrast

/-- A lower bound on the actual finite-window optimum. The small cap P
is the pump budget after the reversal. F parametrizes the uncut pulse. -/
theorem cut_lower (hg : 0 < g) (hk : 0 < K) (hf : 0 < F) (hs : 0 < S)
    (cap : F^2 ≤ 4*(g^2+K^2)) (bp : F*ramp F r ≤ P)
    (bs : F*ramp F r+critical_slope g K F*Real.log (1+Real.exp (F*r)) ≤ S) :
    limit g K F*(ramp F r)^2 ≤ sSup (joint g K P S) := by
  have hp := (mul_pos hf (ramp_pos F r)).trans_le bp
  obtain ⟨h⟩ := shape_exists hg hk hf cap
  rw [joint_swap]
  by_contra! less
  let η := (limit g K F*(ramp F r)^2-sSup (joint g K S P))/3
  have hη : 0 < η := div_pos (sub_pos.mpr less) (by norm_num)
  let l := min r (Real.log (η^2/2)/F)
  have hlr : l ≤ r := min_le_left _ _
  have hsmall : 2*ramp F l ≤ η^2 := by
    have H := (le_div_iff₀' hf).mp (min_le_right r (Real.log (η^2/2)/F))
    have L := Real.exp_le_exp.mpr H
    rw [Real.exp_log (by positivity)] at L
    have hi : ramp F l ≤ Real.exp (F*l) :=
      div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le)
    linarith only [L,hi]
  obtain ⟨v,iv,hv⟩ := exists_motion hlr g K h.pump_cont (Shape.stokes_cont F)
  have ex : (v.y r)^2 ∈ joint g K S P := by
    refine ⟨l,r,h.pumpPulse,Shape.stokesPulse F,v,hlr,h.pump_cont,Shape.stokes_cont F,iv,hv,
      (Contrast.cost h hg hf hlr cap).trans bs,?_,rfl⟩
    rw [Shape.stokes_cost]
    linear_combination bp + F*(ramp_pos F l).le
  have out := le_csSup (joint_bdd hg hs hp K) ex
  have lower := Contrast.observed h hg hlr iv hv hη hsmall
  unfold η at lower
  linarith only [less,out,lower]

end
end Chain
