import FullOrbit.VolterraOp

/-! A determinant of divided circular kernels. The clipping records
the lower limit of a convolution, including its endpoint. -/
noncomputable section
namespace FullOrbit.Chord
open Set Real

def h (s : ℝ) : ℝ := sin (s/2)
def ramp (s : ℝ) : ℝ := h (max s 0)
def Q (t s : ℝ) : ℝ := h s * h (t-s)
def g (t s : ℝ) : ℝ := ramp (t-s)^2 / h t^2
def A (t x s : ℝ) : ℝ := g t s - g x s

variable {s y x t : ℝ}

lemma h_pos (h₁ : 0 < t) (h₂ : t < 2*π) : 0 < h t :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

lemma h_nn (h₁ : 0 ≤ t) (h₂ : t ≤ 2*π) : 0 ≤ h t :=
  sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)

lemma rh (h₁ : s ≤ y) : ramp (y-s) = h (y-s) := by
  rw [ramp,max_eq_left (sub_nonneg.mpr h₁)]

lemma rz (h₁ : y ≤ s) : ramp (y-s) = 0 := by
  rw [ramp,max_eq_right (sub_nonpos.mpr h₁)]
  simp [h]

lemma cg (t : ℝ) : Continuous (g t) := by unfold g ramp h; fun_prop
lemma cq (t : ℝ) : Continuous (Q t) := by unfold Q h; fun_prop
lemma ca (t x : ℝ) : Continuous (A t x) := (cg t).sub (cg x)

lemma minors (t s y : ℝ) :
    h y * h (t-s) - h s * h (t-y) = h t * h (y-s) := by
  simp only [h,sub_div,sin_sub]
  ring

lemma shifted (t x y s : ℝ) :
    h (t-y)*h (x-s) - h (t-s)*h (x-y) = h (t-x)*h (y-s) := by
  have m := minors (t-s) (y-s) (x-s)
  rw [show t-s-(y-s)=t-y by ring, show t-s-(x-s)=t-x by ring,
      show x-s-(y-s)=x-y by ring] at m
  linarith

lemma q_nn (hl : t < 2*π) (hs : s ∈ Icc 0 t) : 0 ≤ Q t s :=
  mul_nonneg (h_nn hs.1 (hs.2.trans hl.le))
    (h_nn (sub_nonneg.mpr hs.2) (by linarith [hs.1]))

lemma g_le (hl : t < 2*π) (hs : 0 ≤ s) (hx : x ∈ Ioc 0 t) : g x s ≤ g t s := by
  unfold g
  rcases le_total x s with h₁|h₁
  · rw [rz h₁,zero_pow (by decide : 2 ≠ 0),zero_div]
    positivity
  rw [rh h₁,rh (h₁.trans hx.2)]
  have ht := h_pos (hx.1.trans_le hx.2) hl
  have ha := h_pos hx.1 (hx.2.trans_lt hl)
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (h_nn (sub_nonneg.mpr h₁)
    (by linarith [hx.2])) ht.le)
  have he := minors t s x
  have nn := mul_nonneg (h_nn hs (by linarith [hx.2]))
    (h_nn (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
  linarith

private lemma first_sign (hl : t < 2*π) (hs : 0 ≤ s)
    (hy : y ∈ Icc s t) (hx : x ∈ Ioc 0 t) :
    0 ≤ Q t y * g x s - Q t s * g x y := by
  rcases le_total x y with h₁|h₁
  · have hq := q_nn hl (show y ∈ Icc 0 t from ⟨hs.trans hy.1,hy.2⟩)
    unfold g
    rw [rz h₁,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,sub_zero]
    positivity
  unfold g Q
  rw [rh h₁,rh (hy.1.trans h₁),← mul_div_assoc,← mul_div_assoc,← sub_div]
  have pos : ∀ l ∈ Icc (0:ℝ) t, 0 ≤ h l :=
    fun l h => h_nn h.1 (h.2.trans hl.le)
  have he : 0 ≤ h y*h (x-s)-h s*h (x-y) := by
    rw [minors]
    exact mul_nonneg (pos x ⟨hx.1.le,hx.2⟩)
      (pos _ ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩)
  have hf : 0 ≤ h (t-y)*h (x-s) - h (t-s)*h (x-y) := by
    rw [shifted]
    exact mul_nonneg (pos _ ⟨sub_nonneg.mpr hx.2,by linarith [hx.1]⟩)
      (pos _ ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩)
  have hp := mul_nonneg he (mul_nonneg (pos (t-y) ⟨sub_nonneg.mpr hy.2,
    by linarith [hy.1]⟩) (pos (x-s) ⟨by linarith [hy.1],by linarith [hx.2]⟩))
  have hr := mul_nonneg hf (mul_nonneg (pos s ⟨hs,hy.1.trans hy.2⟩)
    (pos (x-y) ⟨sub_nonneg.mpr h₁, by linarith [hx.2,hy.1]⟩))
  exact div_nonneg (by linarith only [hp,hr]) (sq_nonneg _)

private lemma diff (hl : t < 2*π) (hx : x ∈ Ioc 0 t) (hs : s ≤ x) :
    A t x s = h s*h (t-x)/(h t*h x)*(h (t-s)/h t+h (x-s)/h x) := by
  have ht := h_pos (hx.1.trans_le hx.2) hl
  have ha := h_pos hx.1 (hx.2.trans_lt hl)
  have step : h (t-s)/h t-h (x-s)/h x = h s*h (t-x)/(h t*h x) := by
    field_simp
    linarith only [minors t s x]
  rw [← step,A,g,g,rh hs,rh (hs.trans hx.2)]
  ring

private lemma second_sign_inside (hl : t < 2*π) (hs : 0 ≤ s)
    (hy : y ∈ Icc s x) (hx : x ∈ Ioc 0 t) :
    0 ≤ Q t y*A t x s - Q t s*A t x y := by
  have ht := h_pos (hx.1.trans_le hx.2) hl
  have ha := h_pos hx.1 (hx.2.trans_lt hl)
  rw [diff hl hx (hy.1.trans hy.2),diff hl hx hy.2]
  unfold Q
  have hs' := h_nn hs (hy.1.trans (hy.2.trans (hx.2.trans hl.le)))
  have hy' := h_nn (hs.trans hy.1) (hy.2.trans (hx.2.trans hl.le))
  have hd := h_nn (sub_nonneg.mpr hx.2) (by linarith [hx.1])
  have he := h_nn (sub_nonneg.mpr hy.1) (by linarith [hy.2,hx.2])
  calc
    _ = h s*h y*h (t-x)/(h t*h x^2) *
        (h (t-y)*h (x-s) - h (t-s)*h (x-y)) := by field_simp; ring
    _ ≥ 0 := by rw [shifted]; positivity

private lemma second_sign (hl : t < 2*π) (hs : 0 ≤ s)
    (hy : y ∈ Icc s t) (hx : x ∈ Ioc 0 t) :
    0 ≤ Q t y*A t x s - Q t s*A t x y := by
  rcases le_total y x with h₁|h₁
  · exact second_sign_inside hl hs ⟨hy.1,h₁⟩ hx
  have hy' : y ∈ Ioc 0 t := ⟨hx.1.trans_le h₁,hy.2⟩
  have h₀ := second_sign_inside hl hs (show y ∈ Icc s y from ⟨hy.1,le_rfl⟩) hy'
  have hg : g x y = g y y := by
    simp only [g,rz h₁,rz (le_refl y),zero_pow (by decide : 2 ≠ 0),zero_div]
  have he := mul_le_mul_of_nonneg_left (g_le (hy.2.trans_lt hl) hs
    (show x ∈ Ioc 0 y from ⟨hx.1,h₁⟩)) (q_nn hl
      (show y ∈ Icc 0 t from ⟨hy'.1.le,hy.2⟩))
  unfold A at *
  rw [hg]
  linarith only [h₀,he]

/-- The nonpositive half of the antisymmetric kernel can be discarded. -/
theorem bracket (hl : t < 2*π) (hs : s ∈ Icc 0 t)
    (hy : y ∈ Icc 0 t) (hx : x ∈ Ioc 0 t) :
    Q t y*A t x s - Q t s*A t x y ≤ h (t-s)/h t * (ramp (y-s)*h (t-y)) := by
  rcases le_total y s with h₁|h₁
  · rw [rz h₁,zero_mul,mul_zero]
    linarith only [second_sign hl hy.1 (show s ∈ Icc y t from ⟨h₁,hs.2⟩) hx]
  have ht := h_pos (hx.1.trans_le hx.2) hl
  have e : Q t y*g t s - Q t s*g t y = h (t-s)/h t * (ramp (y-s)*h (t-y)) := by
    rw [g,g,rh hs.2,rh hy.2,rh h₁,Q,Q]
    field_simp
    linarith only [congrArg (fun z => z*h (t-s)*h (t-y)) (minors t s y)]
  rw [← e]
  unfold A
  linarith only [first_sign hl hs.1 (show y ∈ Icc s t from ⟨h₁,hy.2⟩) hx]

end FullOrbit.Chord
