import Pair.Duration
import Pair.Sharp

/-! # The value of one pooled budget and a necessary pulse duration -/
namespace Chain
noncomputable section

variable {l r g K F M c m : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

namespace Balance

private theorem remainder (b : Balance g K F m c) (hlr : l ≤ r)
    (hF : 0 < F) (hp : Continuous p) (hs : Continuous s) (hz : Motion g K p s l r z)
    (iz : Prepared z l) (hM : M = F+c) (budget : fluence p l r+fluence s l r ≤ 2*F) :
    M*m*|z.y r| ≤ F ∧ c*fluence (misfit M p z) l r ≤ 2*M*(F-M*m*|z.y r|) := by
  have H := b.residual hlr hp hs hz iz hM budget
  have hi : 0 ≤ fluence (misfit M p z) l r :=
    intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
  have hc := b.cost
  have hM0 : 0 < M := hM.symm ▸ add_pos_of_pos_of_nonneg hF hc
  have hsq : (M*m*|z.y r|+c)^2 ≤ M^2 := by
    linarith only [H,sq_nonneg (M*z.x r-c),mul_nonneg hc hi]
  have h₁ : M*m*|z.y r|+c ≤ M := by nlinarith only [hsq,hM0]
  constructor
  · linarith only [h₁,hM]
  · have hh : 2*M*(F-M*m*|z.y r|) = M^2-(M*m*|z.y r|+c)^2 +
        (M-(M*m*|z.y r|+c))^2 := by
      linear_combination -2*M * hM
    rw [hh]
    linarith only [H,sq_nonneg (M*z.x r-c),sq_nonneg (M-(M*m*|z.y r|+c))]

theorem pooled_upper (b : Balance g K F m c) (hF : 0 < F) {y : ℝ}
    (hy : y ∈ pooled g K (2*F)) : y ≤ envelope g K F F := by
  obtain ⟨l,r,p,s,w,hlr,hp,hs,iz,hz,budget,rfl⟩ := hy
  have h := (b.remainder hlr hF hp hs hz iz rfl budget).1
  have hc := b.cost
  have hm := b.positive
  have Ha : |w.y r| ≤ F/((F+c)*m) := (le_div_iff₀' (by positivity)).mpr h
  rw [b.value,← sq_abs (w.y r)]
  exact pow_le_pow_left₀ (abs_nonneg _) Ha 2

theorem finite (b : Balance g K F m c) (hlr : l ≤ r) (hg : 0 < g) (hF : 0 < F)
    (hp : Continuous p) (hs : Continuous s) (hz : Motion g K p s l r z) (iz : Prepared z l)
    (hM : M = F+c) (budget : fluence p l r+fluence s l r ≤ 2*F) :
    c*F*(z.y r)^2 ≤ (Real.exp (2*M*(r-l))-1)*(M*m)^2*(envelope g K F F-(z.y r)^2) := by
  have hc := b.cost
  have hm := b.positive
  have hM0 : 0 < M := hM.symm ▸ add_pos_of_pos_of_nonneg hF hc
  let d := Real.exp (2*M*(r-l))-1
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (sub_nonneg.mpr hlr)))
  have ht := (b.remainder hlr hF hp hs hz iz hM budget).2
  have hlaunch := Startup.launch hlr hM0 hg hp hz iz
  have h₁ : c*(z.y r)^2 ≤ d*(F-M*m*|z.y r|) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*M by positivity)
    change 2*M*(z.y r)^2 ≤ d*fluence (misfit M p z) l r at hlaunch
    linear_combination c * hlaunch + d * ht
  have gap : (M*m)^2*(envelope g K F F-(z.y r)^2) = F^2-(M*m*|z.y r|)^2 := by
    rw [b.value,← hM,mul_pow (M*m),sq_abs]
    field_simp
  rw [mul_assoc (Real.exp _-1),gap]
  change c*F*(z.y r)^2 ≤ d*_
  have hn := mul_nonneg (mul_nonneg (mul_nonneg hM0.le hm.le) (abs_nonneg (z.y r)))
    (mul_nonneg hc (sq_nonneg (z.y r)))
  linear_combination (F+M*m*|z.y r|) * h₁ + hn

end Balance

/-- Spending a common budget optimally has the same value as imposing
the equal split in advance. This also covers the plateau. -/
theorem total_curve (hg : 0 < g) (hK : 0 < K) (hF : 0 < F) :
    let B := min F (threshold g K)
    IsLUB (pooled g K (2*F)) (envelope g K B B) := by
  have h := equal_curve hg hK hF
  refine ⟨?_,fun _ hb => h.2 (fun _ hz => hb (pool_contains _ _ _ hz))⟩
  have hQ := threshold_pos hg K
  have hcrit := threshold_sq g K
  rcases le_total F (threshold g K) with le | le
  · rw [min_eq_left le]
    exact fun _ => (balance hg hK hF ((pow_le_pow_left₀ hF.le le 2).trans_eq hcrit)).pooled_upper hF
  · rw [min_eq_right le]
    have he := (equal_sharp hg hK hQ hcrit.le).unique
      (saturated hg hK hQ hcrit le_rfl le_rfl)
    rw [he]
    rintro _ ⟨_,_,_,_,_,hlr,hp,hs,iz,hz,_,rfl⟩
    exact (unrestricted hlr hg hK hQ hcrit hp hs hz iz).le

/-- A nonzero output reached in finite time pays for a positive population gap
below saturation. This holds even if the two expenditures can be reallocated. -/
theorem duration_limit (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (cap : F^2 ≤ 4*(g^2+K^2)) (hp : Continuous p) (hs : Continuous s)
    (hz : Motion g K p s l r z) (iz : Prepared z l)
    (budget : fluence p l r+fluence s l r ≤ 2*F) :
    let M := F+charge g K F
    charge g K F * F*(z.y r)^2 ≤ (Real.exp (2*M*(r-l))-1)*(M*ratio g K F)^2*
      (envelope g K F F-(z.y r)^2) :=
  (balance hg hK hF cap).finite hlr hg hF hp hs hz iz rfl budget

end
end Chain
