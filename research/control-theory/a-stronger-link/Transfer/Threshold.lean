import Transfer.Duration
import Transfer.Sharp

/-! # The threshold where the fluence cap stops costing population

At this budget the two controls coincide. Capping both at the threshold
gives the same supremum as allowing either drive to be arbitrarily strong. -/
namespace Chain
noncomputable section

variable {g K F Q P S : ℝ}

/-- The critical fluence of each drive. -/
def threshold (g K : ℝ) : ℝ := 2 * Real.sqrt (g^2+K^2)

/-- The set with independent caps on both controls. -/
def joint (g K P S : ℝ) : Set ℝ :=
  {u | ∃ (l r : ℝ) (p s : ℝ → ℝ) (z : Amplitudes),
    l ≤ r ∧ Continuous p ∧ Continuous s ∧ Prepared z l ∧ Motion g K p s l r z ∧
    fluence p l r ≤ P ∧ fluence s l r ≤ S ∧ (z.y r)^2 = u}

theorem threshold_sq (g K : ℝ) : (threshold g K)^2 = 4*(g^2+K^2) := by
  rw [threshold,mul_pow,Real.sq_sqrt (by positivity)]
  norm_num

theorem threshold_pos (hg : 0 < g) (K : ℝ) : 0 < threshold g K := by
  unfold threshold
  positivity

theorem Shape.coincide (h : Shape g K Q) (hg : 0 < g) (hK : 0 < K) (hQ : 0 < Q)
    (crit : Q^2 = 4*(g^2+K^2)) : h.pumpPulse = Shape.stokesPulse Q := by
  have he : (2*(2*K^2+g*(Q+2*g)))*h.q^2 = (2*(2*K^2+g*(Q+2*g)))*1 := by
    linear_combination -(Q+2*g) * h.decay + 2*K*h.q * h.link + crit
  have hsq := mul_left_cancel₀ (show 2*(2*K^2+g*(Q+2*g)) ≠ 0 by positivity) he
  have hq : h.q = 1 := by nlinarith only [h.qpos, hsq]
  funext t
  have hs : h.source t = 1-ramp Q t := by
    have H := h.source_sq t
    rw [hsq,one_mul] at H
    nlinarith only [H,h.source_pos t,ramp_lt_one Q t]
  unfold Shape.pumpPulse Shape.stokesPulse
  rw [hs,hq]
  have hr := sub_pos.mpr (ramp_lt_one Q t)
  field_simp
  ring

/-- At the critical budget the shape-independent bound holds without either cap.
The value agrees with the square of the established unrestricted amplitude. -/
theorem unrestricted {l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}
    (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hQ : 0 < Q)
    (crit : Q^2 = 4*(g^2+K^2)) (hp : Continuous p) (hs : Continuous s)
    (h : Motion g K p s l r z) (init : Prepared z l) :
    (z.y r)^2 < limit g K Q :=
  strict_or_threshold hlr hg hK hQ crit.le hp hs h init (Or.inr (Or.inr crit))

theorem unrestricted_value (hg : 0 < g) (hK : 0 < K) :
    limit g K (threshold g K) = (K / (Real.sqrt (g^2+K^2)+g))^2 := by
  have hh : 0 < Real.sqrt (g^2+K^2) := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ g^2+K^2 by positivity)
  unfold limit threshold
  field_simp
  nlinarith only [hs]

/-- At threshold and above, two simultaneous caps cost no loss in the supremum. -/
theorem saturated (hg : 0 < g) (hK : 0 < K) (hQ : 0 < Q)
    (crit : Q^2 = 4*(g^2+K^2)) (hP : Q ≤ P) (hS : Q ≤ S) :
    IsLUB (joint g K P S) (limit g K Q) := by
  constructor
  · rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,_,_,rfl⟩
    exact (unrestricted hlr hg hK hQ crit hp hs hz iz).le
  · intro b hb
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨T,hT,he⟩ := long_enough hQ hε
    obtain ⟨h⟩ := shape_exists hg hK hQ crit.le
    obtain ⟨v, iv, hv⟩ := exists_motion (neg_le_self hT) g K h.pump_cont (Shape.stokes_cont Q)
    have hfit : fluence h.pumpPulse (-T) T ≤ Q := by
      rw [h.coincide hg hK hQ crit]
      exact fits hQ _ _
    have hu : (v.y T)^2 ∈ joint g K P S :=
      ⟨-T,T,h.pumpPulse,Shape.stokesPulse Q,v,neg_le_self hT,h.pump_cont,
       Shape.stokes_cont Q,iv,hv,hfit.trans hP,(fits hQ _ _).trans hS,rfl⟩
    linarith only [h.finite_lower hg hK hQ hT iv hv, he, hb hu]

/-- The complete single-drive curve for every positive budget. -/
theorem full_curve (hg : 0 < g) (hK : 0 < K) (hF : 0 < F) (side : Side) :
    IsLUB (outputs g K F side) (limit g K (min F (threshold g K))) := by
  have hQ := threshold_pos hg K
  have crit := threshold_sq g K
  rcases le_total F (threshold g K) with h | h
  · rw [min_eq_left h]
    exact sharp hg hK hF (by rw [← crit]; exact pow_le_pow_left₀ hF.le h 2) side
  rw [min_eq_right h]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,_,rfl⟩
    exact (unrestricted hlr hg hK hQ crit hp hs hz iz).le
  · intro b hb
    apply (sharp hg hK hQ crit.le side).2
    rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,hb',rfl⟩
    exact hb ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,hb'.trans h,rfl⟩

/-- The difference of the reciprocal efficiencies is quadratic in the shortfall from Q. -/
theorem shorter_cap (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (crit : Q^2 = 4*(g^2+K^2)) (h : F < Q) : limit g K F < limit g K Q := by
  have hQ := hF.trans h
  have he : denominator g K F*Q - denominator g K Q*F = g*Q*(Q-F)^2 := by
    unfold denominator
    linear_combination -(g*(Q-F)) * crit
  have hn := mul_pos (mul_pos hg hQ) (sq_pos_of_pos (sub_pos.mpr h))
  have hs : denominator g K Q*F < denominator g K F*Q := sub_pos.mp (he.trans_gt hn)
  unfold limit
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  unfold denominator at hs
  linarith only [mul_lt_mul_of_pos_left hs (show 0 < 2*K^2 by positivity)]

/-- Necessary and sufficient separate budgets for the unrestricted supremum. -/
theorem saturated_iff (hg : 0 < g) (hK : 0 < K) (hQ : 0 < Q)
    (crit : Q^2 = 4*(g^2+K^2)) :
    IsLUB (joint g K P S) (limit g K Q) ↔ Q ≤ P ∧ Q ≤ S := by
  refine ⟨?_, fun hs => saturated hg hK hQ crit hs.1 hs.2⟩
  intro hl
  have need (B : ℝ) (hb : B = P ∨ B = S) : Q ≤ B := by
    by_contra! hsmall
    let F := max B (Q/2)
    have hF : 0 < F := (half_pos hQ).trans_le (le_max_right _ _)
    have hsub : F < Q := max_lt hsmall (half_lt_self hQ)
    apply (shorter_cap hg hK hF crit hsub).not_ge
    apply hl.2
    rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,hP,hS,rfl⟩
    have hc : F^2 ≤ 4*(g^2+K^2) := (pow_le_pow_left₀ hF.le hsub.le 2).trans_eq crit
    apply upper hlr hg hK hF hc hp hs hz iz
    rcases hb with h | h
    · exact Or.inl (hP.trans (h ▸ (le_max_left B (Q/2))))
    · exact Or.inr (hS.trans (h ▸ (le_max_left B (Q/2))))
  exact ⟨need P (Or.inl rfl),need S (Or.inr rfl)⟩

end
end Chain
