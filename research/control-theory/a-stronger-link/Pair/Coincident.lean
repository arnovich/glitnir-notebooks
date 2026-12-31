import Pair.Reset

/-! # The common pulse on and above the matching line

Both drives are F times the same bell. The ideal input travels on a straight
line as a function of logistic progress. The limit holds even under the
extra requirement that the two waveforms coincide pointwise. -/

namespace Chain
noncomputable section

/-- Experiments in which the drives coincide. -/
def identical (g K F : ℝ) : Set ℝ :=
  {u | ∃ (l r : ℝ) (p : ℝ → ℝ) (z : Amplitudes), l ≤ r ∧ Continuous p ∧
    Prepared z l ∧ Motion g K p p l r z ∧ fluence p l r ≤ F ∧ (z.y r)^2 = u}

theorem identical_subset (g K F : ℝ) : identical g K F ⊆ joint g K F F := by
  rintro _ ⟨l,r,p,z,hlr,hp,iz,hz,bp,rfl⟩
  exact ⟨l,r,p,p,z,hlr,hp,hp,iz,hz,bp,bp,rfl⟩

namespace Coincident

variable {g K F q A : ℝ}

/-- The two intermediate amplitudes have the same envelope. -/
def wave (F q A : ℝ) : Amplitudes :=
  ⟨fun t => 1-q*ramp F t, fun t => q*bell F t, fun t => A*bell F t, fun t => A*ramp F t⟩

theorem pulse (l r : ℝ) (link : 2*K*q = (F+2*g)*A)
    (source : 2*F = (F+2*g)*q + 2*K*A) :
    Motion g K (Shape.stokesPulse F) (Shape.stokesPulse F) l r (wave F q A) := by
  constructor
  · intro t _
    refine (((ramp_rate F t).const_mul q).const_sub 1).hasDerivWithinAt.congr_deriv ?_
    unfold Shape.stokesPulse wave
    ring
  · intro t _
    refine ((bell_rate F t).const_mul q).hasDerivWithinAt.congr_deriv ?_
    simp only [wave,Shape.stokesPulse]
    linear_combination -(bell F t/2) * source
  · intro t _
    refine ((bell_rate F t).const_mul A).hasDerivWithinAt.congr_deriv ?_
    simp only [wave,Shape.stokesPulse]
    linear_combination -(bell F t/2) * link
  · intro t _
    refine ((ramp_rate F t).const_mul A).hasDerivWithinAt.congr_deriv ?_
    unfold Shape.stokesPulse wave
    ring

private theorem truncate {T η : ℝ} (hT : 12*ramp F (-T) ≤ η^2)
    (hq : q^2 ≤ 1) (ha : A^2 ≤ 1) :
    defect (wave F q A) (-T) ≤ η^2 ∧ (A-(wave F q A).y T)^2 ≤ η^2 := by
  have hr := ramp_pos F (-T)
  have he : defect (wave F q A) (-T) = (q^2+A^2)*ramp F (-T) := by
    simp only [defect,wave,mul_pow,bell_sq]
    ring
  constructor
  · rw [he]
    linear_combination hT + ramp F (-T) * hq + ramp F (-T) * ha + 10 * hr.le
  · have hy : A - (wave F q A).y T = A*ramp F (-T) := by
      simp only [wave,ramp_neg]
      ring
    rw [hy,mul_pow]
    have hs : (ramp F (-T))^2 ≤ ramp F (-T) := by
      rw [sq]
      exact mul_le_of_le_one_left hr.le (ramp_lt_one F _).le
    linarith only [mul_le_of_le_one_left (sq_nonneg (ramp F (-T))) ha, hs,hT,hr]

end Coincident

variable {g K F : ℝ}

/-- An explicit finite pulse for any prescribed population tolerance. -/
theorem paired_witness (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (cap : F^2 ≤ 4*(g^2+K^2)) (line : 4*K^2 ≤ (F+2*g)*(F+2*g))
    {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ identical g K F, envelope g K F F - ε ≤ z := by
  let D := (F+2*g)*(F+2*g)+4*K^2
  let A := 4*K*F/D
  let q := 2*F*(F+2*g)/D
  have hd : 0 < D := by unfold D; positivity
  have ha : 0 < A := by unfold A; positivity
  have hb : A ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    unfold D
    linarith only [sq_nonneg (F-2*K),mul_pos hg hF,sq_nonneg g]
  have hq : q ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    unfold D
    linarith only [cap]
  have hA2 : A^2 ≤ 1 := by nlinarith only [ha,hb]
  have hq2 : q^2 ≤ 1 := by
    have hh : 0 < q := by unfold q; positivity
    nlinarith only [hh,hq]
  have eq : envelope g K F F = A^2 := by
    rw [envelope, ite_eq_left line]
    unfold A D
    rw [div_pow]
    ring
  have link : 2*K*q = (F+2*g)*A := by unfold q A; ring
  have source : 2*F = (F+2*g)*q + 2*K*A := by
    unfold q A D
    field_simp
  obtain ⟨T,ht,hT⟩ := long_enough hF (show 0 < (ε/4)^2 by positivity)
  have hw := Coincident.pulse (-T) T link source
  have hp := Shape.stokes_cont F
  obtain ⟨v, iv, hv⟩ := exists_motion (neg_le_self ht) g K hp hp
  have htr := Coincident.truncate hT hq2 hA2
  refine ⟨(v.y T)^2, ⟨-T,T,Shape.stokesPulse F,v,neg_le_self ht,hp,iv,hv,fits hF _ _,rfl⟩, ?_⟩
  rw [eq]
  linarith only [reset_bound (neg_le_self ht) hg (show 0 < ε/4 by positivity)
    ha.le hb hw htr.1 htr.2 iv hv]

theorem equal_upper (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (cap : F^2 ≤ 4*(g^2+K^2)) {z : ℝ} (hz : z ∈ joint g K F F) :
    z ≤ envelope g K F F := by
  have h : (F-2*g)*(F+2*g) ≤ 4*K^2 := by linarith only [cap]
  exact two_caps hg hK hF hF h h hz

/-- Identical waveforms suffice when the matching line has been reached. -/
theorem identical_sharp (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (cap : F^2 ≤ 4*(g^2+K^2)) (line : 4*K^2 ≤ (F+2*g)*(F+2*g)) :
    IsLUB (identical g K F) (envelope g K F F) := by
  refine ⟨fun _ h => equal_upper hg hK hF cap (identical_subset _ _ _ h), ?_⟩
  intro b hb
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨z,hz,hclose⟩ := paired_witness hg hK hF cap line hε
  linarith only [hclose,hb hz]

end
end Chain
