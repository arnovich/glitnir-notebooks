import Mathlib.Analysis.Real.Pi.Bounds
import OrbitLoss.Pulse

/-!
# Comparing forced second-order equations

For a displacement z and velocity difference u, take the positive weight
c(t)=1−3(t−π/4)²/2. The coordinates X=z/c and Y=c u−c' z satisfy
X'=Y/c² and Y'=c u'+3z. This choice makes the second component turn
inwards on the positive quadrant. An estimate of the squared negative
parts also gives continuity with respect to the forcing.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

def weight (t : ℝ) : ℝ := 1 - 3/2 * (t - π/4)^2
def rate (t : ℝ) : ℝ := -3 * (t - π/4)

lemma weight_bounds {t : ℝ} (ht : t ∈ Icc 0 (π/2)) :
    1/16 ≤ weight t ∧ weight t ≤ 1 ∧ |rate t| ≤ 3 := by
  have h : (t - π/4)^2 ≤ (π/4)^2 := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  unfold weight rate
  rw [abs_le]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [ht.1,ht.2,pi_pos,pi_lt_d2,sq_nonneg (t-π/4)]

lemma weight_pos {t : ℝ} (ht : t ∈ Icc 0 (π/2)) : 0 < weight t :=
  lt_of_lt_of_le (by norm_num) (weight_bounds ht).1

lemma weight_deriv (t : ℝ) : HasDerivAt weight (rate t) t := by
  convert (((((hasDerivAt_id' t).sub_const (π/4)).pow 2).const_mul (3/2)).const_sub 1) using 1
  · rfl
  norm_num [rate]
  ring

lemma rate_deriv (t : ℝ) : HasDerivAt rate (-3) t := by
  simpa only [mul_one] using! (((hasDerivAt_id' t).sub_const (π/4)).const_mul (-3))

def bad (x : ℝ) : ℝ := max (-x) 0

lemma bad_nonneg (x : ℝ) : 0 ≤ bad x := le_max_right _ _
lemma neg_le_bad (x : ℝ) : -x ≤ bad x := le_max_left _ _

lemma bad_deriv (x : ℝ) :
    HasDerivAt (fun t => (bad t)^2) (-2 * bad x) x := by
  have hd (t : ℝ) : HasDerivAt (fun s => s^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  have he := positive_part hd (by norm_num) (-x)
  simpa [bad] using! he.comp x (hasDerivAt_id' x).neg

/-- The nonnegative allowance δ permits a small defect in force ordering.
A zero allowance yields an order comparison. -/
structure Difference (T δ : ℝ) (z u a : ℝ → ℝ) : Prop where
  cz : ContinuousOn z (Icc 0 T)
  cu : ContinuousOn u (Icc 0 T)
  dz : ∀ t ∈ Ioo 0 T, HasDerivAt z (u t) t
  du : ∀ t ∈ Ioo 0 T, HasDerivAt u (a t) t
  limit : ∀ t ∈ Ioo 0 T,
    -5 * bad (z t / weight t) - δ ≤ weight t * a t + 3*z t

def X (z : ℝ → ℝ) (t : ℝ) : ℝ := z t / weight t
def Y (z u : ℝ → ℝ) (t : ℝ) : ℝ := weight t * u t - rate t * z t

variable {T δ : ℝ} {z u a : ℝ → ℝ}

lemma in_window (ht : T ∈ Icc 0 (π/2)) {t : ℝ} (h : t ∈ Icc 0 T) : t ∈ Icc 0 (π/2) :=
  ⟨h.1,h.2.trans ht.2⟩

lemma Difference.restrict (d : Difference T δ z u a) {s : ℝ} (h : s ≤ T) :
    Difference s δ z u a :=
  ⟨d.cz.mono (Icc_subset_Icc_right h),d.cu.mono (Icc_subset_Icc_right h),
    fun _ hu => d.dz _ (Ioo_subset_Ioo_right h hu),
    fun _ hu => d.du _ (Ioo_subset_Ioo_right h hu),
    fun _ hu => d.limit _ (Ioo_subset_Ioo_right h hu)⟩

lemma Difference.cx (d : Difference T δ z u a) (ht : T ∈ Icc 0 (π/2)) :
    ContinuousOn (X z) (Icc 0 T) :=
  d.cz.div (fun t _ => (weight_deriv t).continuousAt.continuousWithinAt)
    (fun _ h => (weight_pos (in_window ht h)).ne')

lemma Difference.cy (d : Difference T δ z u a) : ContinuousOn (Y z u) (Icc 0 T) := by
  have w : Continuous weight := continuous_iff_continuousAt.mpr fun t => (weight_deriv t).continuousAt
  have r : Continuous rate := continuous_iff_continuousAt.mpr fun t => (rate_deriv t).continuousAt
  exact (w.continuousOn.mul d.cu).sub (r.continuousOn.mul d.cz)

lemma Difference.dx (d : Difference T δ z u a) (ht : T ∈ Icc 0 (π/2))
    (t : ℝ) (h : t ∈ Ioo 0 T) :
    HasDerivAt (X z) (Y z u t / (weight t)^2) t := by
  convert (d.dz t h).div (weight_deriv t)
    (weight_pos (in_window ht (Ioo_subset_Icc_self h))).ne' using 1
  · rfl
  unfold Y
  ring

lemma Difference.dy (d : Difference T δ z u a) (t : ℝ) (h : t ∈ Ioo 0 T) :
    HasDerivAt (Y z u) (weight t * a t + 3*z t) t := by
  convert ((weight_deriv t).mul (d.du t h)).sub ((rate_deriv t).mul (d.dz t h)) using 1
  · rfl
  ring

lemma lower_dx {y c : ℝ} (h : 1/16 ≤ c) : -256 * bad y ≤ y / c^2 := by
  rw [le_div_iff₀ (by nlinarith : 0 < c^2)]
  have he := mul_le_mul_of_nonneg_right (show 1 ≤ 256*c^2 by nlinarith) (bad_nonneg y)
  linarith [neg_le_bad y]

lemma dissipation {x y dx dy : ℝ} (h₁ : -256 * bad y ≤ dx)
    (h₂ : -5 * bad x - δ ≤ dy) :
    0 ≤ 264 * ((bad x)^2 + (bad y)^2 + δ^2) - (-2*bad x*dx + -2*bad y*dy) := by
  have ha := mul_le_mul_of_nonneg_left h₁ (bad_nonneg x)
  have hb := mul_le_mul_of_nonneg_left h₂ (bad_nonneg y)
  nlinarith [sq_nonneg (bad x-bad y),sq_nonneg (bad y-δ),
    sq_nonneg (bad x),sq_nonneg (bad y),sq_nonneg δ]

/-- At the endpoint each transformed coordinate is bounded below. -/
theorem Difference.barrier (d : Difference T δ z u a)
    (ht : T ∈ Icc 0 (π/2)) (hδ : 0 ≤ δ) (hz : z 0 = 0) (hu : 0 ≤ u 0) :
    -(exp (132*T)*δ) ≤ X z T ∧ -(exp (132*T)*δ) ≤ Y z u T := by
  let G := fun t => -exp (-264*t) * ((bad (X z t))^2 + (bad (Y z u t))^2 + δ^2)
  have bb : Continuous (fun t => (bad t)^2) :=
    continuous_iff_continuousAt.mpr fun t => (bad_deriv t).continuousAt
  have hc : ContinuousOn G (Icc 0 T) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn.mul
      (((bb.comp_continuousOn (d.cx ht)).add (bb.comp_continuousOn d.cy)).add continuousOn_const)
  let g := fun t => exp (-264*t) *
    (264 * ((bad (X z t))^2 + (bad (Y z u t))^2 + δ^2) -
      (-2*bad (X z t)*(Y z u t / (weight t)^2) +
       -2*bad (Y z u t)*(weight t*a t + 3*z t)))
  have hd (t : ℝ) (hs : t ∈ Ioo 0 T) : HasDerivAt G (g t) t := by
    have h₁ := (bad_deriv _).comp t (d.dx ht t hs)
    have h₂ := (bad_deriv _).comp t (d.dy t hs)
    convert (((hasDerivAt_id' t).const_mul (-264)).exp.neg).mul
      ((h₁.add h₂).add_const (δ^2)) using 1
    · rfl
    simp only [g,Pi.neg_apply,Pi.add_apply,Function.comp_apply]
    ring
  have hg (t : ℝ) (hs : t ∈ Ioo 0 T) : 0 ≤ g t :=
    mul_nonneg (exp_pos _).le (dissipation
      (lower_dx (weight_bounds (in_window ht (Ioo_subset_Icc_self hs))).1) (d.limit t hs))
  have hi := rising hc hd hg (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hy : 0 ≤ Y z u 0 := by
    rw [Y,hz,mul_zero,sub_zero]
    exact mul_nonneg (weight_pos (left_mem_Icc.mpr (by positivity))).le hu
  have h₀ : G 0 = -δ^2 := by
    have he : bad (Y z u 0) = 0 := max_eq_right (neg_nonpos.mpr hy)
    simp [G,he,show X z 0 = 0 by simp [X,hz],show bad 0 = 0 by simp [bad]]
  rw [h₀] at hi
  have h₁ : exp (-264*T) * ((bad (X z T))^2 + (bad (Y z u T))^2 + δ^2) ≤ δ^2 := by
    unfold G at hi
    linarith
  rw [show -264*T = -(264*T) by ring,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h₁
  have h₂ : (bad (X z T))^2 + (bad (Y z u T))^2 ≤ (exp (132*T)*δ)^2 := by
    rw [mul_pow,pow_two (exp _),← exp_add,show 132*T+132*T = 264*T by ring]
    linarith [sq_nonneg δ]
  have hx : bad (X z T) ≤ exp (132*T)*δ :=
    le_of_sq_le_sq (by linarith [sq_nonneg (bad (Y z u T))]) (by positivity)
  have hw : bad (Y z u T) ≤ exp (132*T)*δ :=
    le_of_sq_le_sq (by linarith [sq_nonneg (bad (X z T))]) (by positivity)
  constructor <;> linarith [neg_le_bad (X z T),neg_le_bad (Y z u T)]

end Wind
