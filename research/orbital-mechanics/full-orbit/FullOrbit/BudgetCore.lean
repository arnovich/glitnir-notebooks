import FullOrbit.VolterraOp

/-! The displacement and its area are moments of angular mass loss.
Differentiating two explicit tests avoids an interchange of integrals. -/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory

variable {L p s : ℝ} {X Y : Arc L}

def rho (X Y : Arc L) (s : ℝ) := (X.x s + Y.x s)/2

def lag (s : ℝ) := s - sin s

namespace Budget

lemma nonneg (X Y : Arc L) (s : ℝ) (hs : s ∈ Ioo 0 L) :
    0 ≤ deriv (m X Y) s := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact (m_monotone X Y).derivWithin_nonneg

lemma total (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (hp : p ∈ Icc 0 L) :
    (∫ s in (0:ℝ)..p, deriv (m X Y) s) < 1 := by
  have sub : uIcc 0 p ⊆ uIcc 0 L := by
    rw [uIcc_of_le X.ht,uIcc_of_le hp.1]
    exact Icc_subset_Icc_right hp.2
  rw [(hm.mono sub).integral_deriv_eq_sub]
  have h := m_monotone X Y hp (right_mem_Icc.mpr X.ht) hp.2
  simp only [m,X.q0,Y.q0] at h ⊢
  linarith [X.loss,Y.loss]

lemma cm_rho (X Y : Arc L) : ContinuousOn (rho X Y) (Icc 0 L) :=
  (X.cx.add Y.cx).div_const _

lemma rho_pos (X Y : Arc L) (hs : s ∈ Icc 0 L) : 0 < rho X Y s :=
  half_pos (add_pos (X.pos s hs) (Y.pos s hs))

lemma rho_one (X Y : Arc L) (hs : s ∈ Icc 0 L) : rho X Y s ≤ 1 := by
  unfold rho
  linarith [X.one s hs,Y.one s hs]

/-- These equations apply to a single orbit and also to the mean of two. -/
private structure Driver (L : ℝ) (x v q : ℝ → ℝ) : Prop where
  x0 : x 0 = 1
  v0 : v 0 = 0
  q0 : q 0 = 0
  cx : ContinuousOn x (Icc 0 L)
  cv : ContinuousOn v (Icc 0 L)
  cq : ContinuousOn q (Icc 0 L)
  dx : ∀ s ∈ Ioo 0 L, HasDerivAt x (-v s) s
  dv : ∀ s ∈ Ioo 0 L, HasDerivAt v (x s - 1 + q s) s

private lemma single (X : Arc L) : Driver L X.x X.p X.q :=
  ⟨X.x0,X.p0,X.q0,X.cx,X.cp,X.cq,X.dx,X.dp⟩

private lemma pair (X Y : Arc L) :
    Driver L (rho X Y) (fun s => (X.p s + Y.p s)/2) (m X Y) := by
  refine ⟨by norm_num [rho,X.x0,Y.x0],by simp [X.p0,Y.p0],by simp [m,X.q0,Y.q0],
    cm_rho X Y,(X.cp.add Y.cp).div_const _,cm X Y,?_,?_⟩
  · intro s hs
    convert ((X.dx s hs).add (Y.dx s hs)).div_const 2 using 1
    · rfl
    ring
  intro s hs
  convert ((X.dp s hs).add (Y.dp s hs)).div_const 2 using 1
  unfold rho m
  ring

variable {x v q : ℝ → ℝ}

private lemma test (h : Driver L x v q) (hq : AbsolutelyContinuousOnInterval q 0 L)
    (hp : p ∈ Icc 0 L) (e : ℝ) {A B C : ℝ → ℝ}
    (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    (da : ∀ s, HasDerivAt A (-B s) s) (db : ∀ s, HasDerivAt B (-C s) s)
    (dc : ∀ s, HasDerivAt C (B s - e) s) :
    (∫ s in (0:ℝ)..p, A s * deriv q s) - e * (∫ s in (0:ℝ)..p, 1-x s) =
      A p*q p + B p*v p + C p*(1-x p) := by
  have hl := hp.1.trans hp.2
  have aa := ac_c1 hl ca.continuousOn cb.neg.continuousOn (fun s _ => da s)
  have ab := ac_c1 hl cb.continuousOn cc.neg.continuousOn (fun s _ => db s)
  have ac := ac_c1 hl cc.continuousOn (cb.sub continuous_const).continuousOn (fun s _ => dc s)
  have av := ac_c1 hl h.cv ((h.cx.sub continuousOn_const).add h.cq) h.dv
  have ax := ac_c1 (f := fun s => 1-x s) hl (continuousOn_const.sub h.cx) h.cv
    (fun s hs => by simpa using (h.dx s hs).const_sub 1)
  have sub : uIcc 0 p ⊆ uIcc 0 L := by
    rw [uIcc_of_le hl,uIcc_of_le hp.1]
    exact Icc_subset_Icc_right hp.2
  let W := fun s => A s*q s + B s*v s + C s*(1-x s)
  have aw : AbsolutelyContinuousOnInterval W 0 p :=
    (((aa.fun_mul hq).add (ab.fun_mul av)).add (ac.fun_mul ax)).mono sub
  have hz : W 0 = 0 := by simp [W,h.q0,h.v0,h.x0]
  have hi := (hq.mono sub).intervalIntegrable_deriv.continuousOn_mul ca.continuousOn
  have hj : IntervalIntegrable (fun s => 1-x s) volume 0 p :=
    ((continuousOn_const.sub h.cx).mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi (hj.const_mul e)]
  refine Eq.trans ?_ (aw.integral_deriv_eq_sub.trans (by rw [hz,sub_zero]))
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hq.ae_differentiableAt,volume.ae_ne p] with s hd hn hs
  have hu := sub (uIoc_subset_uIcc hs)
  rw [uIoc_of_le hp.1] at hs
  have hc : s ∈ Ioo 0 L := ⟨hs.1,(lt_of_le_of_ne hs.2 hn).trans_le hp.2⟩
  symm
  apply HasDerivAt.deriv
  convert (((da s).fun_mul (hd hu).hasDerivAt).add ((db s).fun_mul (h.dv s hc))).add
    ((dc s).fun_mul ((h.dx s hc).const_sub 1)) using 1
  ring

private lemma formulas (h : Driver L x v q) (hq : AbsolutelyContinuousOnInterval q 0 L)
    (hp : p ∈ Icc 0 L) :
    1-x p = (∫ s in (0:ℝ)..p, ker (p-s)*deriv q s) ∧
    (∫ s in (0:ℝ)..p, 1-x s) = ∫ s in (0:ℝ)..p, lag (p-s)*deriv q s := by
  have d (s : ℝ) : HasDerivAt (fun t => p-t) (-1) s := (hasDerivAt_id' s).const_sub p
  have dk (s : ℝ) : HasDerivAt (fun t => ker (p-t)) (-sin (p-s)) s := by
    simpa [ker] using (d s).cos.const_sub 1
  have ds (s : ℝ) : HasDerivAt (fun t => sin (p-t)) (-cos (p-s)) s := by
    simpa using (d s).sin
  constructor
  · have hh := test h hq hp 0 (ker_cont p) (by fun_prop) (by fun_prop) dk ds
      (fun s => by simpa using (d s).cos)
    simpa [ker] using hh.symm
  have dj (s : ℝ) : HasDerivAt (fun t => lag (p-t)) (-ker (p-s)) s := by
    convert (d s).sub (d s).sin using 1
    · rfl
    simp [ker]
    ring
  have hh := test h hq hp 1 (A := fun s => lag (p-s)) (B := fun s => ker (p-s))
    (C := fun s => sin (p-s)) (by unfold lag; fun_prop) (ker_cont p) (by fun_prop)
    dj dk (fun s => by simpa [ker] using ds s)
  symm
  simpa [ker,lag,sub_eq_zero] using hh

theorem inverse (hq : AbsolutelyContinuousOnInterval X.q 0 L) (hp : p ∈ Icc 0 L) :
    1-X.x p = ∫ s in (0:ℝ)..p, ker (p-s)*deriv X.q s := (formulas (single X) hq hp).1

theorem area (hq : AbsolutelyContinuousOnInterval X.q 0 L) (hp : p ∈ Icc 0 L) :
    (∫ s in (0:ℝ)..p, 1-X.x s) = ∫ s in (0:ℝ)..p, lag (p-s)*deriv X.q s :=
  (formulas (single X) hq hp).2

theorem mean (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (hp : p ∈ Icc 0 L) :
    1-rho X Y p = ∫ s in (0:ℝ)..p, ker (p-s)*deriv (m X Y) s :=
  (formulas (pair X Y) hm hp).1

theorem mean_area (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (hp : p ∈ Icc 0 L) :
    (∫ s in (0:ℝ)..p, 1-rho X Y s) = ∫ s in (0:ℝ)..p, lag (p-s)*deriv (m X Y) s :=
  (formulas (pair X Y) hm hp).2

end Budget
end FullOrbit
