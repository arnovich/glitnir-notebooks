import Rigidity.Cubic

/-! # A quadratic bound for the rate of the cubic test

Each of the three coefficients in the rate is a linear form in
(a,b,p,s). Its row depends continuously on the four amplitudes.
Their compact range gives one constant for every pulse window. -/
namespace Chain.Rigidity
open Set Assist Metric
noncomputable section

variable {g K P S l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

theorem in_ball {x a b y : ℝ} (h : x^2+a^2+b^2+y^2 ≤ 1) :
    ![x,a,b,y] ∈ closedBall (0 : Vector) 1 := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  have H : (![x,a,b,y] i)^2 ≤ (1:ℝ)^2 := by
    fin_cases i <;> linarith! only [h,sq_nonneg x,sq_nonneg a,sq_nonneg b,sq_nonneg y]
  simpa using sq_le_sq.mp H

theorem state_bound (hg : 0 < g) (hz : Motion g K p s l r z) (iz : Prepared z l)
    {t : ℝ} (ht : t ∈ Icc l r) : population z t ≤ 1 := by
  have sub := Icc_subset_Icc (le_refl l) ht.2
  have h : Motion g K p s l t z :=
    ⟨fun x hx => (hz.input x (sub hx)).mono sub,fun x hx => (hz.first x (sub hx)).mono sub,
      fun x hx => (hz.second x (sub hx)).mono sub,fun x hx => (hz.output x (sub hx)).mono sub⟩
  have a : 0 ≤ fluence z.a l t := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have b : 0 ≤ fluence z.b l t := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have hi : population z l = 1 := by
    simp [population,iz.1,iz.2.1,iz.2.2.1,iz.2.2.2]
  exact (le_add_of_nonneg_right (show 0 ≤ 2*g*(fluence z.a l t+fluence z.b l t)
    by positivity)).trans_eq ((h.loss ht.1).trans hi)

private theorem cauchy {B L : ℝ} (hB : 0 < B) (E F H e f h j : ℝ)
    (he : E^2+F^2+H^2 ≤ B*L) :
    2*j*(E*e+F*f+H*h) ≤ j^2*L+B*(e^2+f^2+h^2) := by
  apply le_of_mul_le_mul_left _ hB
  linear_combination j^2 * he + sq_nonneg (j*E-B*e) + sq_nonneg (j*F-B*f) +
    sq_nonneg (j*H-B*h)

private theorem triple {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e f h : ℝ) :
    e^2+f^2+h^2 ≤ (1/a+1/b+1/c)*(a*e^2+b*f^2+c*h^2) := by
  have mon (x y : ℝ) (hx : 0 < x) : 1/x*(x*y) = y := by field_simp
  rw [add_mul,add_mul,mul_add,mul_add,mul_add (1/b),mul_add (1/b),mul_add (1/c),
    mul_add (1/c),mon a _ ha,mon b _ hb,mon c _ hc]
  linarith only [show 0 ≤ 1/a*(b*f^2) by positivity,show 0 ≤ 1/a*(c*h^2) by positivity,
    show 0 ≤ 1/b*(a*e^2) by positivity,show 0 ≤ 1/b*(c*h^2) by positivity,
    show 0 ≤ 1/c*(a*e^2) by positivity,show 0 ≤ 1/c*(b*f^2) by positivity]

namespace Parameters

variable (q : Parameters g K P S)

private theorem compact_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ x a b y : ℝ, x^2+a^2+b^2+y^2 ≤ 1 →
      weight (q.rowE x a b y) + weight (q.rowF x y) + weight (q.rowH x y) ≤ B := by
  let W := fun v : Vector => weight (q.rowE (v 0) (v 1) (v 2) (v 3)) +
      weight (q.rowF (v 0) (v 3)) + weight (q.rowH (v 0) (v 3))
  have hc : Continuous W := by
    simp [W,weight,size,rowE,rowF,rowH,level]
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Vector) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x a b y hv
  have H := hB _ (in_ball hv)
  rw [Real.norm_eq_abs] at H
  exact (le_abs_self _).trans (H.trans (le_max_left _ _))

theorem rate_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x a b y p s j : ℝ, x^2+a^2+b^2+y^2 ≤ 1 →
      2*j*q.rate x a b y p s ≤ j^2*size a b p s + C*q.cost (a-q.m*b) (p-q.M*a) (s-q.N*b) := by
  obtain ⟨B,hB,bnd⟩ := q.compact_rows
  have hw := add_pos_of_nonneg_of_pos q.wnonneg (mul_pos (by norm_num : (0:ℝ) < 2) q.gpos)
  have hc := div_pos q.cpos (sq_pos_of_pos q.mpos')
  have hd := div_pos q.dpos (sq_pos_of_pos q.npos)
  refine ⟨B*(1/(q.w+2*g)+1/(q.c/q.M^2)+1/(q.d/q.N^2)),by positivity,?_⟩
  intro x a b y p s j hv
  have ha := mul_le_mul_of_nonneg_right (bnd _ _ _ _ hv)
    (show 0 ≤ size a b p s by unfold size; positivity)
  have he := row_sq (q.rowE x a b y) a b p s
  have hf := row_sq (q.rowF x y) a b p s
  have hh := row_sq (q.rowH x y) a b p s
  have H := add_le_add (add_le_add he hf) hh
  rw [add_mul,add_mul] at ha
  have h := cauchy hB _ _ _ (a-q.m*b) (p-q.M*a) (s-q.N*b) j (H.trans ha)
  rw [mul_assoc B]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (triple hw hc hd _ _ _) hB.le))

end Parameters
end
end Chain.Rigidity
