import Fast.Mixing

/-! # A comparison curve for strong middle coupling

Order the budgets so P ≤ S. Once the larger one reaches P+4g
the optimum of the equal-occupation relaxation stops changing.
The mixing estimate makes the relaxation accurate at large K. -/
namespace Chain
noncomputable section

def fast_value (g P S : ℝ) : ℝ :=
  let p := min P S
  let z := min (max P S) (p+4*g)
  4*p*z/(p+z+4*g)^2

namespace Fast

def width (g P S : ℝ) : ℝ := min S (P+4*g)
def rate (g P Z : ℝ) : ℝ := (P+Z+4*g)/2

def leakage (g P S : ℝ) : ℝ := 1/2+(1+g)*(1/(2*g))+P+S

variable {g K P S Z M y : ℝ}

theorem ordered (h : P ≤ S) (g : ℝ) :
    fast_value g P S = P*width g P S / rate g P (width g P S)^2 := by
  simp only [fast_value,rate,width,min_eq_left h,max_eq_right h]
  rw [div_pow,div_div_eq_mul_div]
  ring

theorem swap (g P S : ℝ) : fast_value g P S = fast_value g S P := by
  simp only [fast_value,min_comm P S,max_comm P S]

private theorem tangent {x A B : ℝ}
    (hg : 0 < g) (hp : 0 < P) (hZ : P ≤ Z) (hm : M = rate g P Z)
    (loss : x^2+y+2*g*(A+B) ≤ 1) (src : 2*M*(1-x) ≤ P+M^2*A) :
    M*y ≤ P+M*((Z-P)/2)*(A-B)-M*(2*g-(Z-P)/2)*B := by
  have h : 0 < M := by rw [hm,rate]; linarith
  have h₀ : 0 ≤ M-P := by rw [hm,rate]; linarith
  apply le_of_mul_le_mul_left _ h
  have H := mul_le_mul_of_nonneg_left src h₀
  unfold rate at hm
  linear_combination M^2 * loss + H + sq_nonneg (M*x-(M-P)) + M^2*A*hm

private theorem combine {A B : ℝ} (hg : 0 < g) (hp : 0 < P)
    (hZ : P ≤ Z) (hz : Z = width g P S) (hm : M = rate g P Z)
    (out : y ≤ S*B)
    (h : M*y ≤ P+M*((Z-P)/2)*(A-B)-M*(2*g-(Z-P)/2)*B) :
    M^2*y ≤ P*Z+M*Z*((Z-P)/2)*(A-B) := by
  have hM : 0 < M := by rw [hm,rate]; linarith
  have hb : (2*g-(Z-P)/2)*y ≤ (2*g-(Z-P)/2)*Z*B := by
    rcases le_total S (P+4*g) with t | t
    · rw [width,min_eq_left t] at hz
      rw [hz,mul_assoc]
      exact mul_le_mul_of_nonneg_left out (by linarith only [t])
    · rw [width,min_eq_right t] at hz
      rw [hz]
      exact le_of_eq (by ring)
  have hZ' := hp.trans_le hZ
  unfold rate at hm
  linear_combination Z*h + M*hb + M*y*hm

theorem upper (hg : 0 < g) (hk : 0 < K) (hp : 0 < P) (hps : P ≤ S)
    (hz : Z = width g P S) (hm : M = rate g P Z) (hy : y ∈ joint g K P S) :
    y ≤ P*Z/M^2 + (Z*((Z-P)/2)*leakage g P S/M)/K := by
  have hZ : P ≤ Z := by rw [hz,width]; exact le_min hps (by linarith)
  have hZ' := hp.trans_le hZ
  have hM : 0 < M := by rw [hm,rate]; linarith
  have hd := sub_nonneg.mpr hZ
  obtain ⟨l,r,p,s,w,hlr,cp,cs,iw,hw,bp,bs,rfl⟩ := hy
  have loss : (w.x r)^2+(w.y r)^2+2*g*(fluence w.a l r+fluence w.b l r) ≤ 1 := by
    have H := hw.loss hlr
    simp only [population,iw.1,iw.2.1,iw.2.2.1,iw.2.2.2] at H
    linarith only [H,sq_nonneg (w.a r),sq_nonneg (w.b r)]
  have src : 2*M*(1-w.x r) ≤ P+M^2*fluence w.a l r := by
    have H := square_integral hlr cp.continuousOn hw.a_cont 1 M
    rw [hw.source hlr cp,iw.1] at H
    linarith only [H,bp]
  have out := capped_cross hlr cs hw.b_cont (hp.trans_le hps) bs
  rw [hw.signal hlr cs,iw.2.2.2,sub_zero] at out
  have est := combine hg hp hZ hz hm out (tangent hg hp hZ hm loss src)
  have total : fluence w.a l r+fluence w.b l r ≤ 1/(2*g) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [loss,sq_nonneg (w.x r),sq_nonneg (w.y r)]
  have a : occupied w r ≤ 1 := by
    have H := Rigidity.state_bound hg hw iw (Set.right_mem_Icc.mpr hlr)
    unfold population at H
    unfold occupied
    linarith only [H,sq_nonneg (w.x r),sq_nonneg (w.y r)]
  have bind : K*(fluence w.a l r-fluence w.b l r) ≤ leakage g P S := by
    have H := (abs_le.mp (mix hlr hg cp cs hw iw.2.2.1
      (fun _ ht => (Rigidity.state_bound hg hw iw ht).trans (by norm_num)))).2
    unfold leakage
    linear_combination H + (1/2)*a + (1+g)*total + bp + bs
  apply le_of_mul_le_mul_left _ (show 0 < M^2*K by positivity)
  have E : M^2*K*(P*Z/M^2+(Z*((Z-P)/2)*leakage g P S/M)/K) =
      K*(P*Z)+M*Z*((Z-P)/2)*leakage g P S := by field_simp
  rw [E]
  linear_combination K*est + M*Z*((Z-P)/2)*bind

end Fast
end
end Chain
