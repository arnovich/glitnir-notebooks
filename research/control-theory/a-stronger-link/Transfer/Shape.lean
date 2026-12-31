import Transfer.Chain

/-! # Designing a pulse

The two intermediate amplitudes share an envelope. Its coefficients A and q
are determined by two scalar equations. The inequality on the fluence is
exactly what makes the input amplitude real at every finite time. -/
namespace Chain
noncomputable section

/-- Conditions for an exact matched solution, with final amplitude A at infinity. -/
structure Shape (g K F : ℝ) where
  A : ℝ
  q : ℝ
  positive : 0 < A
  small : A^2 ≤ 1
  qpos : 0 < q
  qsmall : q^2 ≤ 1
  link : 2*K*q = (F+2*g)*A
  decay : F = 2*g*q^2 + 2*K*q*A
  target : A^2 = limit g K F

variable {g K F : ℝ}

theorem shape_exists (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) : Nonempty (Shape g K F) := by
  let A := Real.sqrt (limit g K F)
  let q := (F+2*g)*A/(2*K)
  have hc : 0 < limit g K F := by unfold limit; positivity
  have ha : 0 < A := Real.sqrt_pos.mpr hc
  have hsq : A^2 = limit g K F := Real.sq_sqrt hc.le
  have qsq : q^2 = F*(F+2*g) / (2*(2*K^2+g*(F+2*g))) := by
    unfold q
    rw [div_pow, mul_pow, hsq]
    unfold limit
    field_simp
  have hlink : 2*K*q = (F+2*g)*A := by unfold q; field_simp
  refine ⟨⟨A,q,ha,?_,by unfold q; positivity,?_,hlink,?_,hsq⟩⟩
  · rw [hsq]
    unfold limit
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [show 0 ≤ g*(F+2*g)^2 by positivity, show 0 ≤ g*K^2 by positivity]
  · rw [qsq]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hmax]
  · rw [qsq,hlink,mul_assoc (F+2*g) A A,← sq,hsq]
    unfold limit
    field_simp
    ring

/-- Logistic progress from zero to one. -/
def ramp (F t : ℝ) : ℝ := Real.exp (F*t) / (1 + Real.exp (F*t))

/-- The common envelope of the intermediate amplitudes. -/
def bell (F t : ℝ) : ℝ := Real.exp (F*t/2) / (1 + Real.exp (F*t))

theorem ramp_pos (F t : ℝ) : 0 < ramp F t := by unfold ramp; positivity

theorem ramp_lt_one (F t : ℝ) : ramp F t < 1 := by
  unfold ramp
  apply (div_lt_one (by positivity)).mpr
  linarith

theorem ramp_neg (F t : ℝ) : ramp F (-t) = 1 - ramp F t := by
  unfold ramp
  rw [mul_neg, Real.exp_neg]
  field_simp
  ring

theorem bell_sq (F t : ℝ) : (bell F t)^2 = ramp F t*(1-ramp F t) := by
  unfold bell ramp
  rw [div_pow, sq, ← Real.exp_add, add_halves]
  field_simp
  ring

theorem ramp_rate (F t : ℝ) : HasDerivAt (ramp F) (F * (bell F t)^2) t := by
  have hd := (((hasDerivAt_id' t).const_mul F).exp)
  refine (hd.div (hd.const_add 1) (by positivity)).congr_deriv ?_
  rw [bell_sq]
  simp only [ramp]
  field_simp

theorem bell_rate (F t : ℝ) :
    HasDerivAt (bell F) (F/2*bell F t*(1-2*ramp F t)) t := by
  have hd := (hasDerivAt_id' t).const_mul F
  refine ((hd.div_const 2).exp.div (hd.exp.const_add 1) (by positivity)).congr_deriv ?_
  simp only [bell,ramp]
  field_simp

theorem ramp_cont (F : ℝ) : Continuous (ramp F) :=
  continuous_iff_continuousAt.mpr fun t => (ramp_rate F t).continuousAt

theorem bell_cont (F : ℝ) : Continuous (bell F) :=
  continuous_iff_continuousAt.mpr fun t => (bell_rate F t).continuousAt

end
end Chain
