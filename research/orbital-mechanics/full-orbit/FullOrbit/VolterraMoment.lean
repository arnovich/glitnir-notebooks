import FullOrbit.VolterraChord

/-! Elimination of the forcing parameter for a clamped test. -/

noncomputable section
namespace FullOrbit.Chord
open Set Real MeasureTheory

variable {L x t : ℝ} {X Y : Arc L} {f g₁ : ℝ → ℝ} {a b : ℝ}

def moment (t : ℝ) (f g : ℝ → ℝ) := ∫ s in (0:ℝ)..t, f s*g s

lemma moment_sub {f₁ f₂ : ℝ → ℝ} (t : ℝ) (c₁ : Continuous f₁) (c₂ : Continuous f₂)
    (i : IntervalIntegrable f volume 0 t) (a b : ℝ) :
    moment t (fun s => a*f₁ s-b*f₂ s) f = a*moment t f₁ f-b*moment t f₂ f := by
  unfold moment
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((i.continuousOn_mul c₁.continuousOn).const_mul a)
      ((i.continuousOn_mul c₂.continuousOn).const_mul b)]
  exact intervalIntegral.integral_congr (fun _ _ => by ring)

variable (T : Test (field X Y))

def source (s : ℝ) := gain X Y s * T.k s - D X Y s*T.b

lemma iSource (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (ht : t ∈ Icc 0 L) :
    IntervalIntegrable (source T) volume 0 t := by
  have sub : uIcc 0 t ⊆ Icc 0 L := uIcc_subset_Icc (left_mem_Icc.mpr X.ht) ht
  have iu : uIcc 0 t ⊆ uIcc 0 L := by rwa [uIcc_of_le X.ht]
  exact (((gain_integrable hm).mono_set iu).mul_continuousOn (T.ck.mono sub)).sub
    (((cD X Y).mono sub).intervalIntegrable.mul_const _)

lemma moment_k (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Icc 0 L) (k : T.k 0 = 0) (v : T.v 0 = 0) :
    moment t (fun s => ker (t-s)) (source T) = ker t*T.j 0-T.k t := by
  rw [T.recover_k ht hm k v]
  unfold ker
  rw [← neg_sub _ ((1-cos t)*T.j 0),add_sub_cancel_left,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr (fun _ _ => by unfold source; ring)

lemma moment_v (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Icc 0 L) (k : T.k 0 = 0) (v : T.v 0 = 0) :
    moment t (fun s => sin (t-s)) (source T) = sin t*T.j 0-T.v t := by
  rw [T.recover_v ht hm k v]
  rw [← neg_sub _ (sin t*T.j 0),add_sub_cancel_left,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr (fun _ _ => by unfold source; ring)

private lemma decomp (t s : ℝ) : Q t s =
    (h t/2)*sin (t-s)-(cos (t/2)/2)*ker (t-s) := by
  rw [Q,ker_sq,show sin (t-s) = 2*sin ((t-s)/2)*cos ((t-s)/2) by
    rw [← sin_two_mul,show 2*((t-s)/2)=t-s by ring]]
  unfold h
  have eq := sin_sub (t/2) ((t-s)/2)
  rw [show t/2-(t-s)/2=s/2 by ring] at eq
  rw [eq]
  ring

lemma moment_q (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Icc 0 L) (k : T.k 0 = 0) (v : T.v 0 = 0)
    (kt : T.k t = 0) (vt : T.v t = 0) : moment t (Q t) (source T) = 0 := by
  have eq : Q t = fun s => (h t/2)*sin (t-s)-(cos (t/2)/2)*ker (t-s) :=
    funext (decomp t)
  rw [eq,moment_sub _ (f₁ := fun s => sin (t-s)) (by fun_prop) (ker_cont _)
    (iSource T hm ht),moment_k T hm ht k v,moment_v T hm ht k v,kt,vt,ker_sq]
  unfold h
  rw [show sin t = 2*sin (t/2)*cos (t/2) by rw [← sin_two_mul,show 2*(t/2)=t by ring]]
  ring


private lemma clipped (i : IntervalIntegrable f volume 0 t)
    (hx : x ∈ Ioc 0 t) : moment t (g x) f = moment x (g x) f := by
  have ig := i.continuousOn_mul (cg x).continuousOn
  have sub (a b : ℝ) (ha : a ∈ Icc 0 t) (hb : b ∈ Icc 0 t) : uIcc a b ⊆ uIcc 0 t := by
    rw [uIcc_of_le (hx.1.le.trans hx.2)]
    exact uIcc_subset_Icc ha hb
  have h₀ : (∫ s in x..t, g x s*f s) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_) (by simp)
    rw [uIcc_of_le hx.2]
    intro s hs
    simp [g,rz hs.1]
  unfold moment
  have h := hx.1.le.trans hx.2
  have hh := Ioc_subset_Icc_self hx
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ig.mono_set (sub 0 x (left_mem_Icc.mpr h) hh))
    (ig.mono_set (sub x t hh (right_mem_Icc.mpr h))),h₀,add_zero]

lemma moment_g (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hl : L < 2*π) (ht : t ∈ Ioc 0 L) (hx : x ∈ Ioc 0 t)
    (k : T.k 0 = 0) (v : T.v 0 = 0) :
    moment t (g x) (source T) = T.j 0 - T.k x / ker x := by
  have hi : x ∈ Icc 0 L := ⟨hx.1.le,hx.2.trans ht.2⟩
  have hk := ker_pos hx.1 (hi.2.trans_lt hl)
  rw [clipped (iSource T hm (Ioc_subset_Icc_self ht)) hx]
  apply mul_left_cancel₀ hk.ne'
  rw [mul_sub,mul_div_cancel₀ _ hk.ne',← moment_k T hm hi k v]
  unfold moment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1.le]
  intro s hs
  have hn := h_pos hx.1 (hi.2.trans_lt hl)
  have he : ker x * g x s = ker (x-s) := by
    rw [g,rh hs.2,ker_sq,ker_sq]
    unfold h at *
    field_simp
  dsimp only

  rw [← mul_assoc,he]

lemma moment_a (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hl : L < 2*π) (ht : t ∈ Ioc 0 L) (hx : x ∈ Ioc 0 t)
    (k : T.k 0 = 0) (v : T.v 0 = 0) (kt : T.k t = 0) :
    moment t (A t x) (source T) = T.k x / ker x := by
  have i := iSource T hm (Ioc_subset_Icc_self ht)
  have eq := moment_sub t (cg t) (cg x) i 1 1
  simp only [one_mul] at eq
  rw [show A t x = fun s => g t s - g x s from rfl,eq,
    moment_g T hm hl ht hx k v,
    moment_g T hm hl ht ⟨ht.1,le_rfl⟩ k v,kt,zero_div]
  ring

end FullOrbit.Chord
