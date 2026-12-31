import FullOrbit.Recover

/-!
# An exact identity for two histories in angular coordinates

Writing the rate as x² dq/dθ keeps the original physical rate cap.
The cross term from the clocks cancels against the third adjoint equation.
-/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory OrbitLoss

variable {L s F : ℝ} {X Y : Arc L}

/-- The physical rate, sampled at the time corresponding to the angle s. -/
def rate (A : Arc L) (s : ℝ) := (A.x s)^2 * deriv A.q s

def gap (X Y : Arc L) (s : ℝ) :=
  2 * (rate X s - rate Y s) / ((X.x s)^2 + (Y.x s)^2)

lemma clock_sub (X Y : Arc L) (hs : s ∈ Ioo 0 L) :
    HasDerivAt (fun t => X.t t - Y.t t) (D X Y s * (Y.x s - X.x s)) s := by
  have hx := (X.pos s (Ioo_subset_Icc_self hs)).ne'
  have hy := (Y.pos s (Ioo_subset_Icc_self hs)).ne'
  convert (X.dt s hs).sub (Y.dt s hs) using 1
  unfold D
  field_simp
  ring

lemma gap_eq (hs : s ∈ Ioo 0 L)
    (hx : DifferentiableAt ℝ X.q s) (hy : DifferentiableAt ℝ Y.q s) :
    gap X Y s = deriv X.q s - deriv Y.q s - gain X Y s * (Y.x s - X.x s) := by
  have dm : deriv (m X Y) s = (deriv X.q s + deriv Y.q s)/2 :=
    ((hx.hasDerivAt.add hy.hasDerivAt).div_const 2).deriv
  have h := (sum_pos X Y s (Ioo_subset_Icc_self hs)).ne'
  rw [gap,rate,rate,gain,R,dm]
  field_simp
  ring

variable (K : Test (field X Y))

def Test.score (s : ℝ) :=
  K.k s * (X.q s - Y.q s) - K.v s * (X.p s - Y.p s) +
    (K.raw s - K.k s) * (Y.x s - X.x s) - K.b * (X.t s - Y.t s)

lemma Test.initial : K.score 0 = 0 := by
  simp [Test.score,X.q0,Y.q0,X.p0,Y.p0,X.x0,Y.x0,X.t0,Y.t0]

lemma Test.dscore (hs : s ∈ Ioo 0 L)
    (hx : DifferentiableAt ℝ X.q s) (hy : DifferentiableAt ℝ Y.q s) :
    HasDerivAt K.score (K.k s * gap X Y s) s := by
  have hm : DifferentiableAt ℝ (m X Y) s := (hx.add hy).div_const _
  rw [gap_eq hs hx hy]
  convert ((((K.dk s hs).fun_mul (hx.hasDerivAt.sub hy.hasDerivAt)).sub
    ((K.dv s hs).fun_mul ((X.dp s hs).sub (Y.dp s hs)))).add
      (((K.raw_deriv s hs hm).sub (K.dk s hs)).fun_mul ((Y.dx s hs).sub (X.dx s hs)))).sub
        ((clock_sub X Y hs).const_mul K.b) using 1
  · rfl
  simp only [Test.raw,field,Pi.sub_apply]
  ring

lemma Arc.clock_ac (A : Arc L) : AbsolutelyContinuousOnInterval A.t 0 L :=
  ac_c1 A.ht A.ct (continuousOn_const.div (A.cx.pow 2)
    (fun s h => pow_ne_zero _ (A.pos s h).ne')) A.dt

lemma Arc.position_ac (A : Arc L) : AbsolutelyContinuousOnInterval A.x 0 L :=
  ac_c1 A.ht A.cx A.cp.neg A.dx

lemma Arc.velocity_ac (A : Arc L) : AbsolutelyContinuousOnInterval A.p 0 L :=
  ac_c1 A.ht A.cp ((A.cx.sub continuousOn_const).add A.cq) A.dp

lemma Test.score_ac (hf : 0 < F) (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q) :
    AbsolutelyContinuousOnInterval K.score 0 L := by
  have ak := ac_c1 X.ht K.ck K.cv K.dk
  have av := ac_c1 X.ht K.cv (K.cj.sub ((field X Y).cc.mul K.ck)) K.dv
  exact (((ak.fun_mul ((ac_q X hx hf).sub (ac_q Y hy hf))).sub
    (av.fun_mul (X.velocity_ac.sub Y.velocity_ac))).add
      (((K.raw_ac (ac_m X Y hx hy hf)).sub ak).fun_mul (Y.position_ac.sub X.position_ac))).sub
        ((X.clock_ac.sub Y.clock_ac).const_mul _)

lemma Test.deriv_ae (hf : 0 < F) (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q) :
    ∀ᵐ s ∂volume, s ∈ Ioo 0 L → deriv K.score s = K.k s * gap X Y s := by
  filter_upwards [(ac_q X hx hf).ae_differentiableAt,(ac_q Y hy hf).ae_differentiableAt]
    with s dx dy hs
  have h : s ∈ uIcc 0 L := by rw [uIcc_of_le X.ht]; exact Ioo_subset_Icc_self hs
  exact (K.dscore hs (dx h) (dy h)).deriv

end FullOrbit
