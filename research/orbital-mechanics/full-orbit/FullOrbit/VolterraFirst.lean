import FullOrbit.VolterraOp

/-! Strict positivity for the solution starting at a triple zero. -/

noncomputable section
namespace FullOrbit
open Set Real

variable {L x : ℝ} {X Y : Arc L} {f : ℝ → ℝ} {b : ℝ}

/-- The circular response majorizes the once iterated response on
each nondegenerate prefix. -/
def TripleBound (X Y : Arc L) : Prop :=
  ∀ x ∈ Ioc 0 L, feedback X Y 0 x x (response X Y) < response X Y x

private lemma forward_sign (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (bound : TripleBound X Y) (cf : ContinuousOn f (Icc 0 L))
    (eq : ∀ t ∈ Icc 0 L, f t = b*response X Y t - feedback X Y 0 t t f)
    (hb : 0 < b) (hx : x ∈ Ioc 0 L) : 0 < f x := by
  obtain ⟨B⟩ := exists_barrier hm false
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr X.ht)
    (cf.neg.div B.cont (fun s hs => (B.pos s hs).ne'))
  let M := -f p / B.S p
  have major (s : ℝ) (hs : s ∈ Icc 0 L) : (-M)*B.S s ≤ f s := by
    have hh : -f s ≤ M*B.S s := (div_le_iff₀ (B.pos s hs)).mp (hmax hs)
    linarith
  have upper (r : ℝ) (hr : 0 ≤ r)
      (lo : ∀ s ∈ Icc 0 L, (-r)*B.S s ≤ f s) (t : ℝ) (ht : t ∈ Icc 0 L) :
      f t ≤ b*response X Y t + r * B.S t := by
    have le := feedback_order hm le_rfl ht.1 ht.2 t (B.cont.const_mul (-r)) cf
      (fun s hs => lo s ⟨hs.1,hs.2.trans ht.2⟩)
    rw [feedback_scale] at le
    have lt : feedback X Y 0 t t B.S < B.S t := fb_barrier B hm le_rfl ht.1 ht.2 t
    linarith [eq t ht, mul_le_mul_of_nonneg_left lt.le hr]
  have lower (r : ℝ) (hr : 0 ≤ r)
      (lo : ∀ s ∈ Icc 0 L, (-r)*B.S s ≤ f s) (t : ℝ) (ht : t ∈ Ioc 0 L) :
      -r * B.S t < f t := by
    have le := feedback_order hm le_rfl ht.1.le ht.2 t cf
      (((response_cont X Y).const_mul b).add (B.cont.const_mul r))
      (fun s hs => upper r hr lo s ⟨hs.1,hs.2.trans ht.2⟩)
    change feedback X Y 0 t t f ≤ feedback X Y 0 t t
      (fun s => b*response X Y s + r*B.S s) at le
    rw [feedback_sum hm (left_mem_Icc.mpr X.ht) (Ioc_subset_Icc_self ht) _
      (response_cont X Y) B.cont] at le
    have lt : feedback X Y 0 t t B.S < B.S t := fb_barrier B hm le_rfl ht.1.le ht.2 t
    linarith [eq t (Ioc_subset_Icc_self ht),mul_le_mul_of_nonneg_left lt.le hr,
      mul_lt_mul_of_pos_left (bound t ht) hb]
  have hM : M ≤ 0 := by
    by_contra! h
    rcases hp.1.eq_or_lt with he|hl
    · have h₀ := eq 0 (left_mem_Icc.mpr X.ht)
      simp [response,feedback] at h₀
      simp [M,← he,h₀] at h
    have h' := lower M h.le major p ⟨hl,hp.2⟩
    have he : M*B.S p = -f p := div_mul_cancel₀ _ (B.pos p hp).ne'
    linarith
  have hh (s : ℝ) (hs : s ∈ Icc 0 L) : (-(0:ℝ))*B.S s ≤ f s :=
    (mul_le_mul_of_nonneg_right (neg_le_neg hM) (B.pos s hs).le).trans (major s hs)
  simpa only [neg_zero,zero_mul] using lower 0 le_rfl hh x hx

theorem Test.triple_positive (T : Test (field X Y))
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (bound : TripleBound X Y) (k : T.k 0 = 0) (v : T.v 0 = 0) (j : T.j 0 = 0)
    (c : ℝ) (hc : 0 < c*T.b) (hx : x ∈ Ioc 0 L) : 0 < c*T.k x := by
  refine forward_sign (f := fun s => c*T.k s) hm bound (T.ck.const_mul c) ?_ hc hx
  intro t ht
  rw [T.forward ht hm k v,feedback_scale,j]
  ring

end FullOrbit
