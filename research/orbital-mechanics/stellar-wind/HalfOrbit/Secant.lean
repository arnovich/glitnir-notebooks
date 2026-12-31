import HalfOrbit.Budget
import HalfOrbit.Coefficients

/-! Exact secants in inverse-radius variables. Each trajectory pays for its
own part of the excess coefficient, even if the two radii are equal. -/
noncomputable section
namespace HalfOrbit
open Set Real OrbitLoss LongWind

def radial (x y u v : ℝ) :=
  x*y*(x^2 + x*y + y^2 - (1-u)*x - (1-v)*y)

lemma radial_lower {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -(1:ℝ)/16 ≤ radial x y u v := by
  let m := (x+y)/2
  have hm : 0 ≤ m := by unfold m; positivity
  have hl : 3*m^2 - 2*m ≤ x^2+x*y+y^2-(1-u)*x-(1-v)*y := by
    unfold m
    nlinarith [sq_nonneg (x-y),mul_nonneg hu hx,mul_nonneg hv hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (mul_nonneg hx hy))
  rcases le_total 0 (3*m^2-2*m) with hp|hp
  · exact le_trans (by norm_num) (mul_nonneg (mul_nonneg hx hy) hp)
  have he : x*y ≤ m^2 := by unfold m; nlinarith [sq_nonneg (x-y)]
  refine le_trans ?_ (mul_le_mul_of_nonpos_right he hp)
  have hh : 0 ≤ (2*m-1)^2 * (12*m^2+4*m+1) := by positivity
  linarith

lemma radial_upper {x y u v : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    radial x y u v ≤ 3 * (x*y*(x+y)) / 2 := by
  have hh : x^2 + x*y + y^2 - (1-u)*x - (1-v)*y ≤ 3*(x+y)/2 := by
    nlinarith [hx.1,hx.2,hy.1,hy.2,mul_nonneg (sub_nonneg.mpr hu) hx.1,
      mul_nonneg (sub_nonneg.mpr hv) hy.1,sq_nonneg (x-y)]
  unfold radial
  linarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hx.1 hy.1)]

lemma radial_shape {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    x*y*(x^2+x*y+y^2-4*(x+y)+6) ≤ 1 := by
  let m := √(x*y)
  have h : m^2 = x*y := sq_sqrt (mul_nonneg hx.1 hy.1)
  have hm : 0 ≤ m := sqrt_nonneg _
  have hs : 2*m ≤ x+y := by nlinarith [hx.1,hy.1,sq_nonneg (x-y)]
  have he : m*(2-x-y) ≤ 1-x*y := by
    nlinarith [mul_le_mul_of_nonneg_left hs hm,sq_nonneg (1-m)]
  have hp := mul_nonneg hm (show 0 ≤ 2-x-y by linarith [hx.2,hy.2])
  have hg := (sq_le_sq₀ hp (hp.trans he)).mpr he
  rw [mul_pow,h] at hg
  linarith

lemma radial_excess {x y u v r R : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hr : x*r = 1) (hR : y*R = 1) :
    radial x y u v ≤ 1 + (excess u r + excess v R) := by
  have hx' : u*x ≤ 3-3*x + excess u r := by
    have hh : 0 ≤ excess u r := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right
      (show u-3*(r-1) ≤ excess u r from le_max_left _ _) hx.1,
      mul_le_of_le_one_left hh hx.2]
  have hy' : v*y ≤ 3-3*y + excess v R := by
    have hh : 0 ≤ excess v R := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right
      (show v-3*(R-1) ≤ excess v R from le_max_left _ _) hy.1,
      mul_le_of_le_one_left hh hy.2]
  have hh := add_nonneg (show 0 ≤ excess u r from le_max_right _ _)
    (show 0 ≤ excess v R from le_max_right _ _)
  have hl : x*y ≤ 1 := (mul_le_of_le_one_left hy.1 hx.2).trans hy.2
  unfold radial
  linarith [radial_shape hx hy,mul_le_of_le_one_left hh hl,
    mul_le_mul_of_nonneg_left (add_le_add hx' hy') (mul_nonneg hx.1 hy.1)]


variable {T : ℝ} {q f r R p P θ φ : ℝ → ℝ}

def curvature (q f r R : ℝ → ℝ) (t : ℝ) :=
  radial (r t)⁻¹ (R t)⁻¹ (q t) (f t)

def angular (r R : ℝ → ℝ) (t : ℝ) :=
  (r t)⁻¹*(R t)⁻¹*((r t)⁻¹+(R t)⁻¹)

theorem secant_bounds (ht : T ∈ Icc 0 π) (n : Newton T θ q r p) (m : Newton T φ f R P)
    (d : Law T q) (e : Law T f) :
    Bounds T (curvature q f r R) (angular r R)
      (fun t => excess (q t) (r t) + excess (f t) (R t)) := by
  have x := n.cr.inv₀ (fun s hs => (n.positive s hs).ne')
  have y := m.cr.inv₀ (fun s hs => (m.positive s hs).ne')
  have h₁ (t : ℝ) (h : t ∈ Icc 0 T) : (r t)⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr (n.positive _ h)).le,(inv_le_one₀ (n.positive _ h)).mpr (exterior n d h)⟩
  have h₂ (t : ℝ) (h : t ∈ Icc 0 T) : (R t)⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr (m.positive _ h)).le,(inv_le_one₀ (m.positive _ h)).mpr (exterior m e h)⟩
  have ce : ContinuousOn (fun t => excess (q t) (r t)) (Icc 0 T) :=
    (d.cont.sub ((n.cr.sub (continuousOn_const (c := 1))).const_mul 3)).sup continuousOn_const
  have cf : ContinuousOn (fun t => excess (f t) (R t)) (Icc 0 T) :=
    (e.cont.sub ((m.cr.sub (continuousOn_const (c := 1))).const_mul 3)).sup continuousOn_const
  refine ⟨ht,?_,(x.mul y).mul (x.add y),ce.add cf,
    fun t h => radial_lower (h₁ t h).1 (h₂ t h).1 (d.bounds h).1 (e.bounds h).1,
    fun t h => radial_upper (h₁ t h) (h₂ t h) (d.bounds h).2 (e.bounds h).2,?_,?_,
    fun t h => radial_excess (h₁ t h) (h₂ t h) (inv_mul_cancel₀ (n.positive t h).ne')
      (inv_mul_cancel₀ (m.positive t h).ne'),
    fun _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _),?_,?_⟩
  · exact (x.mul y).mul (((((x.pow 2).add (x.mul y)).add (y.pow 2)).sub
      ((continuousOn_const.sub d.cont).mul x)).sub ((continuousOn_const.sub e.cont).mul y))
  · intro t h
    have := n.positive t h
    have := m.positive t h
    unfold angular
    positivity
  · intro t h
    obtain ⟨a,b⟩ := h₁ t h
    obtain ⟨c,g⟩ := h₂ t h
    exact (mul_le_of_le_one_left (add_nonneg a c) ((mul_le_of_le_one_left c b).trans g)).trans
      (by linarith)
  · intro t h
    have hl : excess (q t) (r t) ≤ 1 := max_le
      (by linarith [(d.bounds h).2,exterior n d h]) zero_le_one
    have hr : excess (f t) (R t) ≤ 1 := max_le
      (by linarith [(e.bounds h).2,exterior m e h]) zero_le_one
    linarith
  rw [intervalIntegral.integral_add (ce.intervalIntegrable_of_Icc ht.1) (cf.intervalIntegrable_of_Icc ht.1)]
  exact (add_le_add (budget n d ht) (budget m e ht)).trans (by rw [← add_div]; norm_num)

lemma secant_eq {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1/x^3 - (1-u)/x^2) - (1/y^3 - (1-v)/y^2) =
      x⁻¹*y⁻¹*(u-v) - radial x⁻¹ y⁻¹ u v*(x-y) ∧
    y⁻¹^2-x⁻¹^2 = x⁻¹*y⁻¹*(x⁻¹+y⁻¹)*(x-y) := by
  unfold radial
  constructor <;> field_simp <;> ring

end HalfOrbit
