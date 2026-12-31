import Rigidity.Bound

/-! # A terminal inequality with no time horizon

The rate estimate holds for every scalar multiplier j. Integrate first,
then select j using the measured change in the moment. The loss identity
controls the total integral of a²+b². -/
namespace Chain.Rigidity
open Set Assist MeasureTheory
noncomputable section

variable {g K P S l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

private theorem size_integral {a b : ℝ → ℝ} (hlr : l ≤ r)
    (ha : ContinuousOn a (Icc l r)) (hb : ContinuousOn b (Icc l r))
    (hp : Continuous p) (hs : Continuous s) :
    (∫ t in l..r, size (a t) (b t) (p t) (s t)) =
      fluence a l r+fluence b l r+fluence p l r+fluence s l r := by
    have int {q : ℝ → ℝ} (h : ContinuousOn q (Icc l r)) : IntervalIntegrable q volume l r :=
      h.intervalIntegrable_of_Icc hlr
    have a1 := int (ha.pow 2)
    have a2 := int (hb.pow 2)
    have a3 := int (hp.continuousOn.pow 2)
    have a4 := int (hs.continuousOn.pow 2)
    unfold size fluence
    exact (intervalIntegral.integral_add ((a1.add a2).add a3) a4).trans
      (congrArg (· + _) ((intervalIntegral.integral_add (a1.add a2) a3).trans
        (congrArg (· + _) (intervalIntegral.integral_add a1 a2))))

private theorem cost_integral {e f h : ℝ → ℝ} (hlr : l ≤ r) (he : ContinuousOn e (Icc l r))
    (hf : ContinuousOn f (Icc l r)) (hh : ContinuousOn h (Icc l r)) (w v u : ℝ) :
    (∫ t in l..r, w*(e t)^2+v*(f t)^2+u*(h t)^2) =
      w*fluence e l r+v*fluence f l r+u*fluence h l r := by
    have int {q : ℝ → ℝ} (h : ContinuousOn q (Icc l r)) : IntervalIntegrable q volume l r :=
      h.intervalIntegrable_of_Icc hlr
    have a1 := int ((continuousOn_const (c := w)).mul (he.pow 2))
    have a2 := int ((continuousOn_const (c := v)).mul (hf.pow 2))
    have a3 := int ((continuousOn_const (c := u)).mul (hh.pow 2))
    unfold fluence
    refine (intervalIntegral.integral_add (a1.add a2) a3).trans ?_
    rw [intervalIntegral.integral_add a1 a2]
    simp only [Pi.mul_apply,Pi.pow_apply,intervalIntegral.integral_const_mul]

theorem integrate {V D L W : ℝ → ℝ} (C j : ℝ) (hlr : l ≤ r)
    (hd : ContinuousOn D (Icc l r)) (hl : ContinuousOn L (Icc l r)) (hw : ContinuousOn W (Icc l r))
    (der : ∀ t ∈ Icc l r, HasDerivWithinAt V (D t) (Icc l r) t)
    (bnd : ∀ t ∈ Icc l r, 2*j*D t ≤ j^2*L t+C*W t) :
    2*j*(V r-V l) ≤ j^2*(∫ t in l..r, L t)+C*(∫ t in l..r, W t) := by
  have int {q : ℝ → ℝ} (h : ContinuousOn q (Icc l r)) : IntervalIntegrable q volume l r :=
    h.intervalIntegrable_of_Icc hlr
  have hi : (∫ t in l..r, 2*j*D t) ≤ ∫ t in l..r, j^2*L t+C*W t :=
    intervalIntegral.integral_mono_on hlr (int (continuousOn_const.mul hd))
      (int ((continuousOn_const.mul hl).add (continuousOn_const.mul hw))) bnd
  have hv : (∫ t in l..r, D t) = V r-V l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
      (fun t ht => (der t ht).continuousWithinAt)
      (fun t ht => (der t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (int hd)
  rw [intervalIntegral.integral_const_mul,hv,
    intervalIntegral.integral_add (f := fun t => j^2*L t) (g := fun t => C*W t) (int ((continuousOn_const (c := j^2)).mul hl))
      (int ((continuousOn_const (c := C)).mul hw)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  exact hi

private theorem test {V D a b e f h : ℝ → ℝ} {C w v u : ℝ}
    (hlr : l ≤ r) (ha : ContinuousOn a (Icc l r)) (hb : ContinuousOn b (Icc l r))
    (hp : Continuous p) (hs : Continuous s) (he : ContinuousOn e (Icc l r))
    (hf : ContinuousOn f (Icc l r)) (hh : ContinuousOn h (Icc l r))
    (hd : ContinuousOn D (Icc l r))
    (der : ∀ t ∈ Icc l r, HasDerivWithinAt V (D t) (Icc l r) t) (j : ℝ)
    (bnd : ∀ t ∈ Icc l r, 2*j*D t ≤ j^2*size (a t) (b t) (p t) (s t) +
      C*(w*(e t)^2+v*(f t)^2+u*(h t)^2)) :
    2*j*(V r-V l) ≤ j^2*(fluence a l r + fluence b l r + fluence p l r + fluence s l r) +
      C*(w*fluence e l r+v*fluence f l r+u*fluence h l r) := by
  let L := fun t => size (a t) (b t) (p t) (s t)
  let W := fun t => w*(e t)^2+v*(f t)^2+u*(h t)^2
  have hl : ContinuousOn L (Icc l r) :=
    (((ha.pow 2).add (hb.pow 2)).add ((hp.continuousOn (s := Icc l r)).pow 2)).add
      ((hs.continuousOn (s := Icc l r)).pow 2)
  have hw : ContinuousOn W (Icc l r) :=
    (((continuousOn_const (c := w)).mul (he.pow 2)).add
      ((continuousOn_const (c := v)).mul (hf.pow 2))).add
      ((continuousOn_const (c := u)).mul (hh.pow 2))
  have hL : (∫ t in l..r, L t) =
      fluence a l r+fluence b l r+fluence p l r+fluence s l r :=
    size_integral hlr ha hb hp hs
  have hW : (∫ t in l..r, W t) = w*fluence e l r+v*fluence f l r+u*fluence h l r :=
    cost_integral hlr he hf hh w v u
  rw [← hL,← hW]
  exact integrate (L := L) (W := W) C j hlr hd hl hw der bnd

private theorem square_bound {C B A Q R : ℝ} (hq : 0 < Q) (ha : A ≤ Q)
    (hi : ∀ j : ℝ, 2*j*B ≤ j^2*A+C*R) : B^2 ≤ Q*C*R := by
  have H := (hi (B/Q)).trans (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) le_rfl)
  field_simp at H
  linarith only [H]

theorem work (hg : 0 < g) (hlr : l ≤ r) (hz : Motion g K p s l r z)
    (iz : Prepared z l) (bp : fluence p l r ≤ P) (bs : fluence s l r ≤ S) :
    fluence z.a l r+fluence z.b l r + fluence p l r + fluence s l r ≤ 1/(2*g)+P+S := by
  have h := hz.loss hlr
  have hi : population z l = 1 := by simp [population,iz.1,iz.2.1,iz.2.2.1,iz.2.2.2]
  refine add_le_add (add_le_add ?_ bp) bs
  rw [le_div_iff₀ (by positivity)]
  have he : 0 ≤ population z r := by unfold population; positivity
  linarith only [h,hi,he]

namespace Parameters

variable (q : Parameters g K P S)

theorem integrated (hg : 0 < g) (hP : 0 < P) (hS : 0 < S) :
    ∃ B : ℝ, 0 < B ∧ ∀ {l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}, l ≤ r →
    Continuous p → Continuous s → Motion g K p s l r z → Prepared z l →
    fluence p l r ≤ P → fluence s l r ≤ S →
    (q.moment (z.x r) (z.a r) (z.b r) (z.y r)-q.moment 1 0 0 0)^2 ≤
      B*(q.cap-q.root (z.x r) (z.a r) (z.b r) (z.y r)+q.boundary (z.x r) (z.y r)) := by
  obtain ⟨C,hC,hb⟩ := q.rate_bound
  refine ⟨(1/(2*g)+P+S)*C,by positivity,?_⟩
  intro l r p s z hlr hp hs hz iz bp bs
  have gap := (q.measured hS hlr hp hs hz iz bp bs).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left gap (by positivity))
  apply square_bound (by positivity) (work hg hlr hz iz bp bs)
  intro j
  have ca := hz.a_cont
  have cb := hz.b_cont
  have cx : ContinuousOn z.x (Icc l r) := fun t ht => (hz.input t ht).continuousWithinAt
  have cy : ContinuousOn z.y (Icc l r) := fun t ht => (hz.output t ht).continuousWithinAt
  have hc : ContinuousOn
      (fun t => q.rate (z.x t) (z.a t) (z.b t) (z.y t) (p t) (s t)) (Icc l r) := by
    simp [rate,applyRow,form,rowE,rowF,rowH,level]
    fun_prop
  have hi := test (e := fun t => z.a t-q.m*z.b t) (f := fun t => p t-q.M*z.a t)
    (h := fun t => s t-q.N*z.b t) (C := C) (w := q.w+2*g) (v := q.c/q.M^2) (u := q.d/q.N^2) hlr ca cb hp hs
    (ca.sub ((continuousOn_const (c := q.m)).mul cb))
    (hp.continuousOn.sub ((continuousOn_const (c := q.M)).mul ca))
    (hs.continuousOn.sub ((continuousOn_const (c := q.N)).mul cb)) hc (q.derivative hz) j
    (fun t ht => hb _ _ _ _ _ _ _ (state_bound hg hz iz ht))
  simpa only [iz.1,iz.2.1,iz.2.2.1,iz.2.2.2,waste] using hi

end Parameters
end
end Chain.Rigidity
