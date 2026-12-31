import FullOrbit.LambdaSource

/-! A nonnegative clamped test has a nonnegative source parameter.
The filtered moment measures the possible return to a double zero. -/
noncomputable section
namespace FullOrbit.Lambda
open Set Real Chord MeasureTheory

variable {L t s u w : ℝ} {X Y : Arc L} (T : Test (field X Y))

lemma param_nonneg (h : L < 2*π) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Ioc 0 L) (k : T.k 0 = 0) (v : T.v 0 = 0)
    (kt : T.k t = 0) (vt : T.v t = 0) (nn : ∀ s ∈ Ioc 0 t, 0 ≤ T.k s) :
    0 ≤ T.b := by
  by_contra! neg
  have cf := (cq t).continuousOn.mul
    (((cD X Y).mono (Icc_subset_Icc_right ht.2)).mul_const (-T.b))
  have sub : Ioc 0 t ⊆ Icc 0 L := fun s hs => ⟨hs.1.le,hs.2.trans ht.2⟩
  have ht' := ht.2.trans_lt h
  have hp : t/2 ∈ Ioc 0 t := by constructor <;> linarith [ht.1]
  have pos := intervalIntegral.integral_pos ht.1 cf
    (fun s hs => mul_nonneg (q_nn ht' (Ioc_subset_Icc_self hs))
      (mul_nonneg (Dpos X Y s (sub hs)).le (neg_nonneg.mpr neg.le)))
    ⟨t/2,Ioc_subset_Icc_self hp,mul_pos
      (show 0 < Q t (t/2) by unfold Q; apply mul_pos <;> apply h_pos <;> linarith [ht.1])
      (mul_pos (Dpos X Y _ (sub hp)) (neg_pos.mpr neg))⟩
  have eq := moment_q T hm (Ioc_subset_Icc_self ht) k v kt vt
  apply pos.not_ge
  refine le_trans ?_ eq.le
  apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le
    (cf.intervalIntegrable_of_Icc ht.1.le)
    ((iSource T hm (Ioc_subset_Icc_self ht)).continuousOn_mul (cq t).continuousOn)
  intro s hs
  have hn := mul_nonneg (gain_nonneg X Y s ⟨hs.1,hs.2.trans_le ht.2⟩)
    (nn s (Ioo_subset_Ioc_self hs))
  apply mul_le_mul_of_nonneg_left _ (q_nn ht' (Ioo_subset_Icc_self hs))
  unfold source
  linarith only [hn]

lemma filtered_moment (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Ioc 0 L) (k : T.k 0 = 0) (v : T.v 0 = 0)
    (kt : T.k t = 0) (vt : T.v t = 0) (u : ℝ) :
    moment t (fun s => wave u (t-s)) (source T) = T.j 0 * wave u t := by
  have hh := moment_sub t (ker_cont t) (f₂ := fun s => sin (t-s)) (by fun_prop)
    (iSource T hm (Ioc_subset_Icc_self ht)) u 1
  rw [moment_k T hm (Ioc_subset_Icc_self ht) k v,
    moment_v T hm (Ioc_subset_Icc_self ht) k v,kt,vt] at hh
  simp only [one_mul,sub_zero] at hh
  unfold wave
  rw [hh]
  ring

lemma test_le (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Ioc 0 L) (k : T.k 0 = 0) (v : T.v 0 = 0)
    (nn : ∀ s ∈ Ioc 0 t, 0 ≤ T.k s) (hs : s ∈ Icc 0 t) :
    T.k s ≤ ker s * T.j 0 + T.b * response X Y s := by
  have he (z : ℝ) (hz : z ∈ Icc 0 s) : (0:ℝ)*T.k z ≤ T.k z := by
    rw [zero_mul]
    rcases hz.1.eq_or_lt with he|hl
    · exact (he ▸ k.ge)
    exact nn z ⟨hl,hz.2.trans hs.2⟩
  have le := feedback_order hm le_rfl hs.1 (hs.2.trans ht.2) s (T.ck.const_mul 0) T.ck he
  rw [feedback_scale,zero_mul] at le
  rw [T.forward ⟨hs.1,hs.2.trans ht.2⟩ hm k v]
  linarith only [le]

def integrand (X Y : Arc L) (t u : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  plus u (t-s) * gain X Y s * f s

lemma integrable (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Ioc 0 L) (u : ℝ) {f : ℝ → ℝ} (cf : Continuous f) :
    IntervalIntegrable (integrand X Y t u f) volume 0 t := by
  have iu : uIcc 0 t ⊆ uIcc 0 L := by
    rw [uIcc_of_le X.ht]
    exact uIcc_subset_Icc (left_mem_Icc.mpr X.ht) (Ioc_subset_Icc_self ht)
  have cp : Continuous (fun s => plus u (t-s)) := (cplus _).comp (by fun_prop)
  exact (((gain_integrable hm).mono_set iu).continuousOn_mul cp.continuousOn).mul_continuousOn
    cf.continuousOn

end FullOrbit.Lambda
