import Pair.Total

/-! # The finite-time price of approaching the pooled optimum -/

namespace Chain
noncomputable section

variable {l r g K F ε : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

theorem duration_log (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (cap : F^2 ≤ 4*(g^2+K^2)) (hp : Continuous p) (hs : Continuous s)
    (hz : Motion g K p s l r z) (iz : Prepared z l)
    (budget : fluence p l r+fluence s l r ≤ 2*F)
    (hε : 0 < ε) (close : envelope g K F F-(z.y r)^2 ≤ ε) :
    let M := F+charge g K F
    Real.log (1 + charge g K F * F*(z.y r)^2/((M*ratio g K F)^2*ε)) ≤ 2*M*(r-l) := by
  let M := F+charge g K F
  have b := balance hg hK hF cap
  have hc := b.cost
  have hm := b.positive
  have hM : 0 < M := by unfold M; positivity
  have H := b.finite hlr hg hF hp hs hz iz (show M = _ from rfl) budget
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (show 0 ≤ 2*M by positivity)
    (sub_nonneg.mpr hlr)))
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [add_comm,← le_sub_iff_add_le]
  apply (div_le_iff₀ (by positivity)).mpr
  linear_combination H + (Real.exp (2*M*(r-l))-1)*(M*ratio g K F)^2 * close

/-- No finite experiment attains the pooled or equal-cap optimum. -/
theorem finite_strict (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hp : Continuous p) (hs : Continuous s) (hz : Motion g K p s l r z) (iz : Prepared z l)
    (budget : fluence p l r+fluence s l r ≤ 2*F) :
    let B := min F (threshold g K)
    (z.y r)^2 < envelope g K B B := by
  have hQ := threshold_pos hg K
  have crit := threshold_sq g K
  dsimp only
  rcases lt_or_ge F (threshold g K) with h | h
  · rw [min_eq_left h.le]
    have cap : F^2 < 4*(g^2+K^2) := by rw [← crit]; nlinarith only [h,hF]
    have hc := charge_pos hg hF cap
    have b := balance hg hK hF cap.le
    have hm := b.positive
    have hv : 0 < envelope g K F F := by rw [b.value]; positivity
    have he := Real.one_le_exp_iff.mpr (mul_nonneg
      (show 0 ≤ 2*(F+charge g K F) by positivity) (sub_nonneg.mpr hlr))
    by_contra! hbad
    have hu := duration_limit hlr hg hK hF cap.le hp hs hz iz budget
    have hx := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr he) (sq_nonneg ((F+charge g K F)*ratio g K F)))
      (sub_nonpos.mpr hbad)
    exact (mul_pos (mul_pos hc hF) (hv.trans_le hbad)).not_ge (hu.trans hx)
  · rw [min_eq_right h,(equal_sharp hg hK hQ crit.le).unique
      (saturated hg hK hQ crit le_rfl le_rfl)]
    exact unrestricted hlr hg hK hQ crit hp hs hz iz

end
end Chain
