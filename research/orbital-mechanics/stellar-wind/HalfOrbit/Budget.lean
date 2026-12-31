import Wind.Comparison
import LongWind.Unique
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A bound on excess curvature using a storage function. The loss is only
monotone and continuous. All derivatives below freeze its current value. -/
noncomputable section
namespace HalfOrbit
open Set Real OrbitLoss LongWind

variable {T F : ℝ} {q r p θ : ℝ → ℝ}

lemma exterior (n : Newton T θ q r p) (d : Law T q) {t : ℝ} (h : t ∈ Icc 0 T) :
    1 ≤ r t :=
  (inv_le_one₀ (n.positive _ h)).mp (sub_nonpos.mp
    (strip (n.motion.restrict h.2) (n.turn.restrict h.2) (d.restrict h) h.1).2.1)

lemma outward (n : Newton T θ q r p) (d : Law T q) (ht : T ∈ Icc 0 π) :
    0 ≤ p T := by
  have hh := rising (g := fun s => 1 - (r s)⁻¹ ^ 2)
    (continuousOn_id.sub n.turn.cont)
    (fun s hs => (hasDerivAt_id' s).sub (n.turn.speed s hs))
    (fun s hs => by
      have u := Ioo_subset_Icc_self hs
      have v := n.positive _ u
      nlinarith [(inv_le_one₀ v).mpr (exterior n d u),inv_pos.mpr v])
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  change 0 - θ 0 ≤ T - θ T at hh
  have hw : θ T ≤ π := by linarith [ht.2,n.turn.start]
  let α := θ T - π/2
  let G := fun s => -(component α θ (fun t => (r t)⁻¹-1) p s + q s * cos (θ s - α))
  have cg : ContinuousOn G (Icc 0 T) :=
    ((n.motion.component_cont n.turn α).add (d.cont.mul
      (continuous_cos.comp_continuousOn (n.turn.cont.sub continuousOn_const)))).neg
  have hg : G T ≤ G 0 := by
    apply touched ht.1 cg
    intro t hs
    refine ⟨fun s => -(component α θ (fun u => (r u)⁻¹-1) p s + q t * cos (θ s - α)),?_,rfl,?_⟩
    · convert ((n.motion.component_deriv n.turn α t hs).add
        (((n.turn.speed t hs).sub_const α).cos.const_mul (q t))).neg using 1
      ring
    intro s hu
    have hz : s ∈ Icc 0 T := ⟨hs.1.le.trans hu.1,hu.2⟩
    obtain ⟨hl,hr⟩ := n.turn.range hz
    exact neg_le_neg (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (d.mono (Ioo_subset_Icc_self hs) hz hu.1)
      (cos_nonneg_of_mem_Icc ⟨by unfold α; linarith, by unfold α; linarith⟩)))
  simpa [G,component,d.start,n.r0,n.p0,show θ T - α = π/2 by unfold α; ring] using hg

def excess (u x : ℝ) := max (u - 3*(x-1)) 0

def reserve (u x y : ℝ) := √((√3*y)^2 + (excess u x)^2) - √3*y

lemma reserve_nonneg (u x y : ℝ) : 0 ≤ reserve u x y := by
  apply sub_nonneg.mpr
  exact le_trans (le_abs_self _) (by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

lemma reserve_zero {u x y : ℝ} (h : u ≤ 3*(x-1)) (hy : 0 ≤ y) :
    reserve u x y = 0 := by
  simp [reserve,excess,max_eq_right (sub_nonpos.mpr h),sqrt_sq_eq_abs,
    abs_of_nonneg (show 0 ≤ √3*y by positivity)]

lemma reserve_spend {u v : ℝ} (x y : ℝ) (hu : u ≤ v) :
    reserve v x y - v ≤ reserve u x y - u := by
  let a := excess u x
  let b := excess v x
  let R := √((√3*y)^2 + a^2)
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hl : b ≤ a+(v-u) := max_le (by linarith [show u-3*(x-1) ≤ a from le_max_left _ _])
    (by linarith)
  have hr : a ≤ R := by
    have := sqrt_le_sqrt (show a^2 ≤ (√3*y)^2 + a^2 from le_add_of_nonneg_left (sq_nonneg _))
    rwa [sqrt_sq ha] at this
  have he : √((√3*y)^2+b^2) ≤ R + (v-u) := by
    rw [sqrt_le_iff]
    refine ⟨by linarith,?_⟩
    have hs : R^2 = (√3*y)^2 + a^2 := sq_sqrt (by positivity)
    nlinarith [(sq_le_sq₀ hb (show 0 ≤ a+(v-u) by linarith)).mpr hl,
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)]
  unfold reserve
  unfold R a b at he
  linarith

lemma reserve_rate {u x y f : ℝ} (hy : 0 ≤ y) (hu : 0 < u-3*(x-1))
    (hf : u-3*(x-1) ≤ f) :
    (2*(√3*y)*(√3*f) + 2*excess u x*(-(3*y))) /
      (2*√((√3*y)^2 + (excess u x)^2)) - √3*f + √3*excess u x ≤ 0 := by
  rw [excess,max_eq_left hu.le]
  have hr : √3*y ≤ √((√3*y)^2 + (u-3*(x-1))^2) := by
    have h := sqrt_le_sqrt (show (√3*y)^2 ≤ (√3*y)^2 + (u-3*(x-1))^2 from
      le_add_of_nonneg_right (sq_nonneg _))
    rwa [sqrt_sq (show 0 ≤ √3*y by positivity)] at h
  generalize hu' : u-3*(x-1) = w at *
  suffices (2*(√3*y)*(√3*f) + 2*w*(-(3*y)))/(2*√((√3*y)^2+w^2)) ≤ √3*(f-w) by
    linarith
  rw [div_le_iff₀ (by positivity)]
  have he := mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (sqrt_nonneg 3) (sub_nonneg.mpr hf))
  have hs : √3*√3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination 2 * he + 2 * y * w * hs

lemma contact {G : ℝ → ℝ} (ht : 0 ≤ T) (hc : ContinuousOn G (Icc 0 T))
    (h : ∀ t ∈ Ioo 0 T, ∃ g k, HasDerivAt g k t ∧ k ≤ 0 ∧ G t = g t ∧
      ∀ z ∈ Icc t T, G z ≤ g z) : G T ≤ G 0 := by
  apply touched ht hc
  intro t hs
  obtain ⟨g,k,hg,hk,eq,hb⟩ := h t hs
  refine ⟨fun s => g s - k*(s-t),?_,by simpa using eq,?_⟩
  · simpa using! hg.sub (((hasDerivAt_id' t).sub_const t).const_mul k)
  exact fun z hz => (hb z hz).trans (by linarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hz.1)])

set_option maxHeartbeats 600000 in
theorem budget (n : Newton T θ q r p) (d : Law T q) (ht : T ∈ Icc 0 π) :
    (∫ t in (0:ℝ)..T, excess (q t) (r t)) ≤ 1 / √3 := by
  let w := fun t => excess (q t) (r t)
  have cw : ContinuousOn w (Icc 0 T) :=
    (d.cont.sub ((n.cr.sub (continuousOn_const (c := 1))).const_mul 3)).sup continuousOn_const
  let I := fun t => ∫ s in (0:ℝ)..t, held ht.1 w s
  have ci : Continuous I := continuous_iff_continuousAt.mpr fun t =>
    (primitive (held_cont ht.1 cw) t).continuousAt
  have di (t : ℝ) (h : t ∈ Icc 0 T) : HasDerivAt I (w t) t := by
    simpa only [held_eq ht.1 w h] using primitive (held_cont ht.1 cw) t
  let G := fun t => reserve (q t) (r t) (p t) - q t + √3*I t
  have cg : ContinuousOn G (Icc 0 T) := by
    have cp := n.cp.const_mul (√3)
    exact (((((cp.pow 2).add (cw.pow 2)).sqrt).sub cp).sub d.cont).add
      (ci.continuousOn.const_mul (√3))
  have hp (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ p s :=
    outward (n.restrict hs.2) (d.restrict hs) ⟨hs.1,hs.2.trans ht.2⟩
  have mr := rising n.cr n.dr (fun s hs => hp s (Ioo_subset_Icc_self hs))
  have hg : G T ≤ G 0 := by
    apply contact ht.1 cg
    intro t h
    have ht' := Ioo_subset_Icc_self h
    have upper (z : ℝ) (hz : z ∈ Icc t T) :
        G z ≤ reserve (q t) (r z) (p z) - q t + √3*I z :=
      add_le_add (reserve_spend _ _ (d.mono ht' ⟨ht'.1.trans hz.1,hz.2⟩ hz.1)) le_rfl
    rcases le_or_gt (q t) (3*(r t-1)) with hw|hw
    · have hzero (z : ℝ) (hz : z ∈ Icc t T) : reserve (q t) (r z) (p z) = 0 := by
        have hu : z ∈ Icc 0 T := ⟨ht'.1.trans hz.1,hz.2⟩
        exact reserve_zero (by linarith [mr ht' hu hz.1]) (hp z hu)
      refine ⟨fun s => 0 - q t + √3*I s,0,?_,le_rfl,?_,?_⟩
      · simpa [w,excess,max_eq_right (sub_nonpos.mpr hw)] using!
          ((di t ht').const_mul (√3)).const_add (0-q t)
      · simp only [G,hzero t (left_mem_Icc.mpr ht'.2)]
      intro z hz
      simpa only [hzero z hz] using upper z hz
    have de := (Wind.upper_deriv _).comp t
      ((((n.dr t h).sub_const 1).const_mul 3).const_sub (q t))
    have ds := (((n.dp t h).const_mul (√3)).pow 2).add de
    have hex : 0 < max (q t-3*(r t-1)) 0 := lt_max_of_lt_left (sub_pos.mpr hw)
    have dg := (((ds.sqrt (by change (√3*p t)^2 + (max (q t-3*(r t-1)) 0)^2 ≠ 0; positivity)).sub
      ((n.dp t h).const_mul (√3))).sub_const (q t)).add ((di t ht').const_mul (√3))
    refine ⟨fun s => reserve (q t) (r s) (p s) - q t + √3*I s,_,dg,?_,rfl,upper⟩
    have hf := (Wind.force_spread (d.bounds ht') le_rfl (exterior n d ht')).1
    simp [Wind.force] at hf
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    apply reserve_rate (hp _ ht') (sub_pos.mpr hw)
    rw [one_div]
    linarith
  have hz : G 0 = 0 := by simp [G,I,n.r0,n.p0,d.start,reserve,excess]
  have hi : I T = ∫ t in (0:ℝ)..T, excess (q t) (r t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun _ h => held_eq ht.1 w h
  rw [← hi,le_div_iff₀ (by positivity)]
  unfold G at hg hz
  linarith [reserve_nonneg (q T) (r T) (p T),d.finish]

end HalfOrbit
