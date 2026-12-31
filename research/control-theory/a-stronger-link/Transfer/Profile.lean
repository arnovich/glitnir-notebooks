import Transfer.Shape

/-! # Exact matching profile

The ideal solution is defined for all real times and approaches the prepared
state only as time tends to minus infinity. A later comparison theorem starts
the same controls from the pure input on a genuinely finite window. -/
namespace Chain.Shape
open Set
noncomputable section

variable {g K F : ℝ} (h : Shape g K F)

/-- This amplitude accounts for the simultaneous left-mode populations. -/
def source (t : ℝ) : ℝ := Real.sqrt ((1 - ramp F t)*(1 - h.q^2*ramp F t))

theorem source_pos (t : ℝ) : 0 < h.source t := by
  have hr := ramp_lt_one F t
  have hr' := (mul_le_of_le_one_left (ramp_pos F t).le h.qsmall).trans_lt hr
  exact Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hr'))

theorem source_sq (t : ℝ) : h.source t ^ 2 = (1 - ramp F t)*(1 - h.q^2*ramp F t) :=
  Real.sq_sqrt (Real.sqrt_pos.mp (h.source_pos t)).le

/-- The targeted outer drive. -/
def stokesPulse (F t : ℝ) : ℝ := F * bell F t

/-- The second drive need not share the same fluence cap. -/
def pumpPulse (t : ℝ) : ℝ :=
  F * bell F t * (1+h.q^2-2*h.q^2*ramp F t) / (2*h.q*h.source t)

def ideal : Amplitudes :=
  ⟨h.source, fun t => h.q * bell F t, fun t => h.A * bell F t, fun t => h.A * ramp F t⟩

theorem stokes_cont (F : ℝ) : Continuous (stokesPulse F) :=
  continuous_const.mul (bell_cont F)

theorem pump_cont : Continuous h.pumpPulse := by
  have hs : Continuous h.source :=
    ((continuous_const.sub (ramp_cont F)).mul
      (continuous_const.sub (continuous_const.mul (ramp_cont F)))).sqrt
  have hn : Continuous (fun t => F * bell F t * (1+h.q^2-2*h.q^2*ramp F t)) :=
    (continuous_const.mul (bell_cont F)).mul
      (continuous_const.sub (continuous_const.mul (ramp_cont F)))
  exact hn.div (continuous_const.mul hs)
    (fun t => (mul_pos (mul_pos zero_lt_two h.qpos) (h.source_pos t)).ne')

private theorem source_rate (t : ℝ) :
    HasDerivAt h.source (-(h.pumpPulse t * (h.q*bell F t))) t := by
  have h₁ := ramp_rate F t
  have hp := Real.sqrt_pos.mp (h.source_pos t)
  have hd := ((h₁.const_sub 1).mul ((h₁.const_mul (h.q^2)).const_sub 1)).sqrt hp.ne'
  refine hd.congr_deriv ?_
  change _ / (2*h.source t) = _
  have hx := h.source_pos t
  have hq := h.qpos
  unfold pumpPulse
  field_simp
  ring

private theorem first_rate (t : ℝ) :
    HasDerivAt (fun t => h.q * bell F t)
      (h.pumpPulse t * h.source t - g * (h.q*bell F t) - K * (h.A*bell F t)) t := by
  refine ((bell_rate F t).const_mul h.q).congr_deriv ?_
  have hx := h.source_pos t
  have hq := h.qpos
  unfold pumpPulse
  field_simp
  linear_combination -(bell F t) * h.decay

private theorem second_rate (t : ℝ) :
    HasDerivAt (fun t => h.A * bell F t)
      (K*(h.q*bell F t) - g*(h.A*bell F t) - stokesPulse F t*(h.A*ramp F t)) t := by
  refine ((bell_rate F t).const_mul h.A).congr_deriv ?_
  unfold stokesPulse
  linear_combination -(bell F t/2) * h.link

/-- No asymptotic approximation enters these equations. -/
theorem ideal_motion (l r : ℝ) : Motion g K h.pumpPulse (stokesPulse F) l r h.ideal := by
  refine ⟨fun t _ => (h.source_rate t).hasDerivWithinAt,
    fun t _ => (h.first_rate t).hasDerivWithinAt,
    fun t _ => (h.second_rate t).hasDerivWithinAt, ?_⟩
  intro t _
  exact ((ramp_rate F t).const_mul h.A).hasDerivWithinAt.congr_deriv
    (by simp only [ideal,stokesPulse]; ring)

theorem stokes_cost (F l r : ℝ) :
    fluence (stokesPulse F) l r = F * (ramp F r - ramp F l) := by
  have hd (t : ℝ) : HasDerivAt (fun u => F*ramp F u) ((stokesPulse F t)^2) t := by
    refine ((ramp_rate F t).const_mul F).congr_deriv ?_
    unfold stokesPulse
    ring
  unfold fluence
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => F*ramp F u)
    (fun t _ => hd t) (((stokes_cont F).pow 2).intervalIntegrable _ _), mul_sub]

end
end Chain.Shape
