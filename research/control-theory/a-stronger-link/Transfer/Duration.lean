import Transfer.Upper

/-! # A strict penalty on every finite interval

The exact free-time supremum is never attained in finite time. This estimate
is uniform over all drive shapes of the specified duration. It does not claim
to solve the fixed-duration optimum. -/
namespace Chain
noncomputable section

variable {l r g K F : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

private theorem stokes_duration (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (hs : Continuous s) (h : Motion g K p s l r z)
    (init : Prepared z l) (budget : fluence s l r ≤ F ∨ F^2 = 4*(g^2+K^2)) :
    (z.y r)^2 * (denominator g K F * (Real.exp (F*(r-l))-1) + 4*g*F^2) ≤
      2*K^2*F * (Real.exp (F*(r-l))-1) := by
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hF.le (sub_nonneg.mpr hlr)))
  have hb := margin hlr hg hK hF hmax hs h init budget
  have hd := delay hlr hF h init
  have hr : (z.y r)^2 ≤ right z r := le_add_of_nonneg_left (sq_nonneg _)
  linear_combination (Real.exp (F*(r-l))-1) * hb + (g*F) * hd + (4*g*F^2) * hr

/-- Uniform finite-duration estimate. At the threshold the fluence premise drops out. -/
theorem duration (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (hp : Continuous p) (hs : Continuous s)
    (h : Motion g K p s l r z) (init : Prepared z l)
    (budget : fluence p l r ≤ F ∨ fluence s l r ≤ F ∨ F^2 = 4*(g^2+K^2)) :
    (z.y r)^2 * (denominator g K F * (Real.exp (F*(r-l))-1) + 4*g*F^2) ≤
      2*K^2*F * (Real.exp (F*(r-l))-1) := by
  rcases budget with h₁ | h₂
  · obtain ⟨w, iw, hw⟩ := exists_motion (neg_le_neg hlr) g K (mirror_cont hs) (mirror_cont hp)
    rw [reciprocal hlr h hw init iw]
    have H := stokes_duration (neg_le_neg hlr) hg hK hF hmax (mirror_cont hp) hw iw
      (Or.inl ((mirror_cost p l r).trans_le h₁))
    rwa [show -l - -r = r-l by ring] at H
  · exact stokes_duration hlr hg hK hF hmax hs h init h₂

private theorem finite_gap {Y N D E δ : ℝ} (hN : 0 < N) (hD : 0 < D)
    (hE : 0 ≤ E) (hd : 0 < δ) (h : Y * (D*E + δ) ≤ N*E) : Y < N / D := by
  rw [lt_div_iff₀ hD]
  by_contra! hle
  have hpos : 0 < Y := pos_of_mul_pos_left (hN.trans_le hle) hD.le
  linarith only [h, mul_pos hpos hd, mul_le_mul_of_nonneg_right hle hE]

theorem strict_or_threshold (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (hp : Continuous p) (hs : Continuous s)
    (h : Motion g K p s l r z) (init : Prepared z l)
    (budget : fluence p l r ≤ F ∨ fluence s l r ≤ F ∨ F^2 = 4*(g^2+K^2)) :
    (z.y r)^2 < limit g K F := by
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hF.le (sub_nonneg.mpr hlr)))
  have hd : 0 < denominator g K F := by unfold denominator; positivity
  exact finite_gap (show 0 < 2*K^2*F by positivity) hd he (show 0 < 4*g*F^2 by positivity)
    (duration hlr hg hK hF hmax hp hs h init budget)

theorem strict_upper (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (hp : Continuous p) (hs : Continuous s)
    (h : Motion g K p s l r z) (init : Prepared z l)
    (budget : fluence p l r ≤ F ∨ fluence s l r ≤ F) : (z.y r)^2 < limit g K F :=
  strict_or_threshold hlr hg hK hF hmax hp hs h init (budget.imp_right Or.inl)

end
end Chain
