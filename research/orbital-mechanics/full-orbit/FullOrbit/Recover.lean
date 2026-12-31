import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import FullOrbit.Density

/-! Recover the third-order Volterra equations for the four angular tests.
The only absolutely continuous datum needed is mean cumulative loss. -/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory

variable {L x : ℝ} {X Y : Arc L}

/-- Coefficient of the feedback term in the angular adjoint. -/
def gain (X Y : Arc L) (s : ℝ) : ℝ := R X Y s * deriv (m X Y) s

lemma gain_nonneg (X Y : Arc L) (s : ℝ) (hs : s ∈ Ioo 0 L) : 0 ≤ gain X Y s := by
  have hr : 0 ≤ R X Y s := by
    have := X.pos s (Ioo_subset_Icc_self hs)
    have := Y.pos s (Ioo_subset_Icc_self hs)
    unfold R
    positivity
  apply mul_nonneg hr
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact (m_monotone X Y).derivWithin_nonneg

lemma gain_integrable (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) :
    IntervalIntegrable (gain X Y) volume 0 L :=
  hm.intervalIntegrable_deriv.continuousOn_mul (by
    rw [uIcc_of_le X.ht]
    exact cR X Y)

lemma ac_c1 {f f' : ℝ → ℝ} (hl : 0 ≤ L)
    (c : ContinuousOn f (Icc 0 L)) (c' : ContinuousOn f' (Icc 0 L))
    (d : ∀ s ∈ Ioo 0 L, HasDerivAt f (f' s) s) :
    AbsolutelyContinuousOnInterval f 0 L := by
  have ci : IntervalIntegrable f' volume 0 L := c'.intervalIntegrable_of_Icc hl
  have h := ci.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 L :=
    (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (h.add hc).congr
  rw [uIcc_of_le hl]
  intro s hs
  have sub : Icc 0 s ⊆ Icc 0 L := Icc_subset_Icc_right hs.2
  rw [Pi.add_apply,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (c.mono sub)
    (fun t ht => d t ⟨ht.1,ht.2.trans_le hs.2⟩)
    ((c'.mono sub).intervalIntegrable_of_Icc hs.1), sub_add_cancel]

variable (T : Test (field X Y))

/-- The third component before adding the continuous compensation. -/
def Test.raw (s : ℝ) : ℝ := T.j s - m X Y s * R X Y s * T.k s

lemma Test.raw_ac (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) :
    AbsolutelyContinuousOnInterval T.raw 0 L := by
  have hj := ac_c1 X.ht T.cj
    ((((field X Y).cd.mul continuousOn_const).add ((field X Y).ce.mul T.ck)).add
      ((field X Y).cf.mul T.cv)) T.dj
  exact hj.sub ((hm.fun_mul (ac_c1 X.ht (cR X Y) (cR' X Y) (dR X Y))).fun_mul
    (ac_c1 X.ht T.ck T.cv T.dk))

lemma Test.raw_deriv (s : ℝ) (hs : s ∈ Ioo 0 L) (hd : DifferentiableAt ℝ (m X Y) s) :
    HasDerivAt T.raw (D X Y s*T.b - gain X Y s*T.k s) s := by
  convert (T.dj s hs).sub ((hd.hasDerivAt.fun_mul (dR X Y s hs)).fun_mul (T.dk s hs)) using 1
  · rfl
  simp only [field,gain]
  ring

private lemma recover {A B C : ℝ → ℝ} (p x : ℝ) (hp : p ∈ Icc 0 L) (hx : x ∈ Icc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    (da : ∀ s, HasDerivAt A (-B s) s) (db : ∀ s, HasDerivAt B (-C s) s)
    (dc : ∀ s, HasDerivAt C (B s) s) :
    (∫ s in p..x, A s*(D X Y s*T.b - gain X Y s*T.k s)) =
      (A x*T.raw x+B x*T.v x+C x*T.k x) -
      (A p*T.raw p+B p*T.v p+C p*T.k p) := by
  have aa := ac_c1 X.ht ca.continuousOn cb.neg.continuousOn (fun s _ => da s)
  have ab := ac_c1 X.ht cb.continuousOn cc.neg.continuousOn (fun s _ => db s)
  have ac := ac_c1 X.ht cc.continuousOn cb.continuousOn (fun s _ => dc s)
  have av := ac_c1 X.ht T.cv (T.cj.sub ((field X Y).cc.mul T.ck)) T.dv
  have ak := ac_c1 X.ht T.ck T.cv T.dk
  let W := fun s => A s*T.raw s+B s*T.v s+C s*T.k s
  have sub : uIcc p x ⊆ Icc 0 L := uIcc_subset_Icc hp hx
  have hw : AbsolutelyContinuousOnInterval W p x := by
    apply (((aa.fun_mul (T.raw_ac hm)).add (ab.fun_mul av)).add (ac.fun_mul ak)).mono
    rw [uIcc_of_le X.ht]
    exact sub
  refine Eq.trans ?_ hw.integral_deriv_eq_sub
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hm.ae_differentiableAt, volume.ae_ne (0:ℝ), volume.ae_ne L] with s hd h₁ h₂ hs
  have hh := sub (uIoc_subset_uIcc hs)
  have hi : s ∈ Ioo 0 L := ⟨lt_of_le_of_ne hh.1 h₁.symm,lt_of_le_of_ne hh.2 h₂⟩
  symm
  apply HasDerivAt.deriv
  rw [uIcc_of_le X.ht] at hd
  convert (((da s).fun_mul (T.raw_deriv s hi (hd hh))).add
    ((db s).fun_mul (T.dv s hi))).add ((dc s).fun_mul (T.dk s hi)) using 1
  simp only [Test.raw,field]
  ring


private lemma kernel_formula {p : ℝ} (hp : p ∈ Icc 0 L) (hx : x ∈ Icc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (k : T.k p = 0) (v : T.v p = 0) :
    T.k x = (1 - cos (x-p))*T.j p +
      ∫ s in p..x, (1-cos (x-s))*(D X Y s*T.b - gain X Y s*T.k s) := by
  have d (s : ℝ) : HasDerivAt (fun t => x-t) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub x
  have h := recover T p x hp hx hm
    (A := fun s => 1-cos (x-s)) (B := fun s => sin (x-s)) (C := fun s => cos (x-s))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s => by simpa using ((d s).cos.const_sub 1))
    (fun s => by simpa using (d s).sin) (fun s => by simpa using (d s).cos)
  simp [Test.raw,k,v] at h
  linarith

theorem Test.recover_k (hx : x ∈ Icc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (k : T.k 0 = 0) (v : T.v 0 = 0) :
    T.k x = (1 - cos x)*T.j 0 +
      ∫ s in (0:ℝ)..x, (1-cos (x-s))*(D X Y s*T.b - gain X Y s*T.k s) := by
  simpa only [sub_zero] using kernel_formula T (left_mem_Icc.mpr X.ht) hx hm k v

theorem Test.recover_back {p : ℝ} (hp : p ∈ Icc 0 L) (hx : x ∈ Icc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (k : T.k p = 0) (v : T.v p = 0) (j : T.j p = 0) :
    T.k x = ∫ s in x..p, (1-cos (x-s))*(gain X Y s*T.k s - D X Y s*T.b) := by
  rw [kernel_formula T hp hx hm k v,j,mul_zero,zero_add,intervalIntegral.integral_symm,
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr (fun _ _ => by ring)

theorem Test.recover_v (hx : x ∈ Icc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (k : T.k 0 = 0) (v : T.v 0 = 0) :
    T.v x = sin x*T.j 0 +
      ∫ s in (0:ℝ)..x, sin (x-s)*(D X Y s*T.b - gain X Y s*T.k s) := by
  have d (s : ℝ) : HasDerivAt (fun t => x-t) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub x
  have h := recover T 0 x (left_mem_Icc.mpr X.ht) hx hm
    (A := fun s => sin (x-s)) (B := fun s => cos (x-s)) (C := fun s => -sin (x-s))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s => by simpa using (d s).sin)
    (fun s => by simpa using (d s).cos) (fun s => by simpa using (d s).sin.fun_neg)
  simp [Test.raw,k,v] at h
  linarith

end FullOrbit
