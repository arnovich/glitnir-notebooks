import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial bounds for homogeneous oscillators

On a positive arc, the sign of a test function's residual controls the
solution starting at zero. Cubic test functions suffice for the estimates
needed at a half period. Reversing the time variable uses the same bounds.
-/

noncomputable section
namespace HalfOrbit.Green
open Real Set

/-- A homogeneous solution with bounded coefficient on a closed interval. -/
structure Arc (H P A : ℝ → ℝ) (a b : ℝ) : Prop where
  cH : ContinuousOn H (Icc a b)
  cP : ContinuousOn P (Icc a b)
  dH : ∀ t ∈ Ioo a b, HasDerivAt H (P t) t
  dP : ∀ t ∈ Ioo a b, HasDerivAt P (-(A t * H t)) t
  lo : ∀ t ∈ Icc a b, -(1:ℝ)/16 ≤ A t
  hi : ∀ t ∈ Icc a b, A t ≤ 3

variable {H P A : ℝ → ℝ} {a b c d : ℝ}

lemma Arc.restrict (h : Arc H P A a b) (hac : a ≤ c) (hdb : d ≤ b) :
    Arc H P A c d :=
  ⟨h.cH.mono (Icc_subset_Icc hac hdb), h.cP.mono (Icc_subset_Icc hac hdb),
    fun _ hu => h.dH _ (Ioo_subset_Ioo hac hdb hu),
    fun _ hu => h.dP _ (Ioo_subset_Ioo hac hdb hu),
    fun _ hu => h.lo _ (Icc_subset_Icc hac hdb hu),
    fun _ hu => h.hi _ (Icc_subset_Icc hac hdb hu)⟩

lemma Arc.neg (h : Arc H P A a b) :
    Arc (fun t => -H t) (fun t => -P t) A a b :=
  ⟨h.cH.neg,h.cP.neg,fun _ hu => (h.dH _ hu).neg,
    fun _ hu => by simpa only [mul_neg] using! (h.dP _ hu).neg,h.lo,h.hi⟩

lemma Arc.flip (h : Arc H P A a b) :
    Arc (fun t => H (a+b-t)) (fun t => -P (a+b-t)) (fun t => A (a+b-t)) a b := by
  have hc : ContinuousOn (fun t => a+b-t) (Icc a b) :=
    continuousOn_const.sub continuousOn_id
  have hm : MapsTo (fun t => a+b-t) (Icc a b) (Icc a b) :=
    fun t ht => by constructor <;> linarith [ht.1,ht.2]
  have ho : MapsTo (fun t => a+b-t) (Ioo a b) (Ioo a b) :=
    fun t ht => by constructor <;> linarith [ht.1,ht.2]
  refine ⟨h.cH.comp hc hm, (h.cP.comp hc hm).neg,?_,?_,
    fun _ ht => h.lo _ (hm ht),fun _ ht => h.hi _ (hm ht)⟩
  · intro t ht
    simpa [Function.comp_def] using!
      (h.dH _ (ho ht)).comp t ((hasDerivAt_id' t).const_sub (a+b))
  · intro t ht
    simpa [Function.comp_def] using!
      ((h.dP _ (ho ht)).comp t ((hasDerivAt_id' t).const_sub (a+b))).neg

/-- Evaluate a Wronskian at the endpoints by the mean value theorem. -/
private lemma Arc.test (h : Arc H P A a b) (hab : a < b) (ha : H a = 0)
    (K J R : ℝ → ℝ) (k0 : K 0 = 0) (j0 : J 0 = 1)
    (dk : ∀ t, HasDerivAt K (J t) t) (dj : ∀ t, HasDerivAt J (R t) t) :
    ∃ t ∈ Ioo a b, K (b-a)*P a - H b =
      (R (b-t) + A t * K (b-t)) * H t * (b-a) := by
  let W := fun t => -(K (b-t)*P t + J (b-t)*H t)
  let w := fun t => (R (b-t) + A t * K (b-t)) * H t
  have ck : Continuous K := continuous_iff_continuousAt.mpr fun t => (dk t).continuousAt
  have cj : Continuous J := continuous_iff_continuousAt.mpr fun t => (dj t).continuousAt
  have ct : ContinuousOn (fun t => b-t) (Icc a b) := continuousOn_const.sub continuousOn_id
  have cw : ContinuousOn W (Icc a b) :=
    (((ck.comp_continuousOn ct).mul h.cP).add ((cj.comp_continuousOn ct).mul h.cH)).neg
  have dw (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt W (w t) t := by
    have dt := (hasDerivAt_id' t).const_sub b
    convert ((((dk _).comp t dt).mul (h.dP t ht)).add
      (((dj _).comp t dt).mul (h.dH t ht))).neg using 1
    · rfl
    simp only [w,Function.comp_apply]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope W w hab cw dw
  refine ⟨t,ht,?_⟩
  have eq := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
  simp [W,w,k0,j0,ha] at eq
  linarith

def upper (s : ℝ) : ℝ := s + s^3/80
def lower (s : ℝ) : ℝ := s - s^3/2

lemma upper_pos {s : ℝ} (hs : 0 < s) : 0 < upper s := by
  unfold upper
  positivity

lemma lower_pos {s : ℝ} (hs : 0 < s) (h : s ≤ 1) : 0 < lower s := by
  unfold lower
  have h2 : s^2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]

lemma Arc.upper_bound (h : Arc H P A a b) (hab : a < b)
    (hlen : b-a ≤ π) (ha : H a = 0) (pos : ∀ t ∈ Ioo a b, 0 < H t) :
    H b ≤ upper (b-a) * P a := by
  have du (t : ℝ) : HasDerivAt upper (1 + 3*t^2/80) t := by
    convert (hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 80) using 1
    · rfl
    norm_num
  have dj (t : ℝ) : HasDerivAt (fun s => 1 + 3*s^2/80) (6*t/80) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul 3).div_const 80).const_add 1 using 1
    norm_num
    ring
  obtain ⟨t,ht,he⟩ := h.test hab ha upper _ _ (by norm_num [upper]) (by norm_num) du dj
  have hs : 0 < b-t := sub_pos.mpr ht.2
  have hi : b-t < 4 := by linarith [pi_lt_four,ht.1]
  have h2 : (b-t)^2 ≤ 16 := by nlinarith
  have hlo := mul_le_mul_of_nonneg_right (h.lo t (Ioo_subset_Icc_self ht))
    (upper_pos hs).le
  have hr : 0 ≤ 6*(b-t)/80 + A t * upper (b-t) := by
    refine le_trans ?_ (add_le_add_right hlo _)
    unfold upper
    linarith [mul_le_mul_of_nonneg_right h2 hs.le]
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg hr (pos t ht).le) (sub_nonneg.mpr hab.le))

lemma Arc.lower_bound (h : Arc H P A a b) (hab : a < b) (hlen : b-a ≤ 1)
    (ha : H a = 0) (pos : ∀ t ∈ Ioo a b, 0 < H t) :
    lower (b-a)*P a ≤ H b := by
  have dl (t : ℝ) : HasDerivAt lower (1 - 3*t^2/2) t := by
    convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 2) using 1
    · rfl
    norm_num
  have dj (t : ℝ) : HasDerivAt (fun s => 1 - 3*s^2/2) (-3*t) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul 3).div_const 2).const_sub 1 using 1
    norm_num
    ring
  obtain ⟨t,ht,he⟩ := h.test hab ha lower _ _ (by norm_num [lower]) (by norm_num) dl dj
  have hs : 0 < b-t := sub_pos.mpr ht.2
  have hi := h.hi t (Ioo_subset_Icc_self ht)
  have hr : -3*(b-t) + A t * lower (b-t) ≤ 0 := by
    have hu := mul_le_mul_of_nonneg_right hi (lower_pos hs (by linarith [ht.1])).le
    unfold lower at *
    linarith [pow_nonneg hs.le 3]
  exact sub_nonpos.mp (he.symm ▸ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hr (pos t ht).le) (sub_nonneg.mpr hab.le))

end HalfOrbit.Green
