import FullOrbit.VolterraOp

/-! A terminal triple zero fixes the sign at the initial point. -/
noncomputable section
namespace FullOrbit
open Set Real

variable {L x : ℝ} {X Y : Arc L} {f : ℝ → ℝ} {b : ℝ}

private lemma back_bound (hx : x ∈ Ioc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (cf : ContinuousOn f (Icc 0 L))
    (eq : ∀ p ∈ Icc 0 x, f p = feedback X Y p x p f - b*reverseResponse X Y p x)
    (hb : 0 ≤ b) : ∀ z ∈ Icc 0 x, f z ≤ -(b*reverseResponse X Y z x) := by
  obtain ⟨B⟩ := exists_barrier hm true
  have sub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.1.le)
    ((cf.div B.cont (fun s hs => (B.pos s hs).ne')).mono sub)
  let M := f p / B.S p
  have major (s : ℝ) (hs : s ∈ Icc 0 x) : f s ≤ M*B.S s :=
    (div_le_iff₀ (B.pos s (sub hs))).mp (hmax hs)
  have nonpos : M ≤ 0 := by
    by_contra! h
    have le := feedback_order hm hp.1 hp.2 hx.2 p cf (B.cont.const_mul M)
      (fun s hs => major s ⟨hp.1.trans hs.1,hs.2⟩)
    rw [feedback_scale] at le
    have lt : feedback X Y p x p B.S < B.S p := fb_barrier B hm hp.1 hp.2 hx.2 p
    have hh := le.trans_lt (mul_lt_mul_of_pos_left lt h)
    have he : M*B.S p = f p := div_mul_cancel₀ _ (B.pos p (sub hp)).ne'
    linarith [eq p hp,mul_nonneg hb (reverse_nonneg X Y hp.1 hp.2 hx.2)]
  have nonpos' (s : ℝ) (hs : s ∈ Icc 0 x) : f s ≤ (0:ℝ)*B.S s :=
    (major s hs).trans (mul_le_mul_of_nonneg_right nonpos (B.pos s (sub hs)).le)
  intro z hz
  have le := feedback_order hm hz.1 hz.2 hx.2 z cf (B.cont.const_mul 0)
    (fun s hs => nonpos' s ⟨hz.1.trans hs.1,hs.2⟩)
  rw [feedback_scale,zero_mul] at le
  linarith [eq z hz]

lemma Test.terminal (T : Test (field X Y)) (hx : x ∈ Ioc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (k : T.k x = 0) (v : T.v x = 0) (j : T.j x = 0) (c : ℝ) (hc : 0 ≤ c*T.b) :
    ∀ z ∈ Icc 0 x, c*T.k z ≤ -(c*T.b*reverseResponse X Y z x) := by
  refine back_bound hx hm (T.ck.const_mul c) ?_ hc
  intro p hp
  rw [T.backward ⟨hp.1,hp.2.trans hx.2⟩ ⟨hx.1.le,hx.2⟩ hm k v j,feedback_scale]
  ring

lemma Test.zero_terminal (T : Test (field X Y)) (hx : x ∈ Ioc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (k : T.k x = 0) (v : T.v x = 0) (j : T.j x = 0) (b : T.b = 0) :
    ∀ z ∈ Icc 0 x, T.k z = 0 := by
  intro z hz
  have h := T.terminal hx hm k v j 1 (by simp [b]) z hz
  have g := T.terminal hx hm k v j (-1) (by simp [b]) z hz
  rw [b] at h g
  linarith

end FullOrbit
