import HalfOrbit.GreenPair

/-!
# Three solutions at the terminal time

Write H for the homogeneous solution with final data (0,−1), V for the
one with data (1,0) and U for the forced solution with data (0,0).
Dividing by U is safe strictly before T. The two derivatives of H/U
and V/U have the same positive denominator. The derivative of the ratio
of their numerators simplifies using the unit homogeneous determinant.
-/

noncomputable section
namespace HalfOrbit.Sign
open Set Real

variable {T : ℝ} {A C v H D V P U W : ℝ → ℝ}

private lemma bounded (k : Bounds T A C v) (t : ℝ) (ht : t ∈ Icc 0 T) : |A t| ≤ 3 := by
  rw [abs_le]
  constructor <;> linarith [k.lo t ht,k.hi t ht,k.cle t ht]

lemma homogeneous (k : Bounds T A C v) (x p : ℝ) (hx : |x| ≤ 1) (hp : |p| ≤ 1) :
    ∃ V P : ℝ → ℝ, Adjoint T A C 0 V P ∧ V T = x ∧ P T = p := by
  obtain ⟨V,P,vT,pT,cv,cp,dv,dp⟩ := linear_exists k.time.1 k.ca (C := fun _ => 0)
    continuousOn_const (bounded k) (fun _ _ => by norm_num) x p hx hp
  exact ⟨V,P,⟨cv,cp,dv,fun t ht => by simpa using dp t ht⟩,vT,pT⟩

lemma pair (k : Bounds T A C v) :
    ∃ H D U W : ℝ → ℝ, Adjoint T A C 0 H D ∧ Adjoint T A C 1 U W ∧
      H T = 0 ∧ D T = -1 ∧ U T = 0 ∧ W T = 0 ∧
      (∀ t ∈ Ico 0 T, 0 < U t) ∧ (∀ t ∈ Ico 0 T, 0 < D t * U t - H t * W t) := by
  obtain ⟨H,D,h,hT,dT⟩ := homogeneous k 0 (-1) (by norm_num) (by norm_num)
  obtain ⟨U,W,uT,wT,cu,cw,du,dw⟩ := linear_exists k.time.1 k.ca k.cc (bounded k)
    (fun t ht => by rw [abs_of_pos (k.cpos t ht)]; exact k.cle t ht) 0 0
    (by norm_num) (by norm_num)
  have u : Adjoint T A C 1 U W := ⟨cu,cw,du,fun t ht => by simpa using dw t ht⟩
  have good := green_pair k h u hT dT uT wT
  exact ⟨H,D,U,W,h,u,hT,dT,uT,wT,fun t ht => (good t ht).1,fun t ht => (good t ht).2⟩

lemma combine {d e : ℝ} (h : Adjoint T A C d H D) (u : Adjoint T A C e U W)
    (r : ℝ) : Adjoint T A C (d-r*e) (fun t => H t-r*U t) (fun t => D t-r*W t) := by
  refine ⟨h.cw.sub (u.cw.const_mul _), h.cp.sub (u.cp.const_mul _),
    fun t ht => (h.dw _ ht).sub ((u.dw _ ht).const_mul _),?_⟩
  intro t ht
  convert (h.dp t ht).sub ((u.dp t ht).const_mul r) using 1
  ring

/-- The numerator of the derivative of H/U. -/
def wedge (H D U W : ℝ → ℝ) (t : ℝ) : ℝ := D t * U t - H t * W t

lemma quotient_cont (h : Adjoint T A C 0 H D) (u : Adjoint T A C 1 U W)
    (pos : ∀ t ∈ Ico 0 T, 0 < U t) :
    ContinuousOn (fun t => H t / U t) (Ico 0 T) :=
  (h.cw.mono Ico_subset_Icc_self).div (u.cw.mono Ico_subset_Icc_self)
    (fun t ht => (pos t ht).ne')

lemma quotient_deriv (h : Adjoint T A C 0 H D) (u : Adjoint T A C 1 U W)
    (pos : ∀ t ∈ Ico 0 T, 0 < U t) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => H t / U t) (wedge H D U W t / (U t)^2) t := by
  convert (h.dw t ht).div (u.dw t ht) (pos t (Ioo_subset_Ico_self ht)).ne' using 1
  unfold wedge
  ring

private lemma wedge_cont (h : Adjoint T A C 0 H D) (u : Adjoint T A C 1 U W) :
    ContinuousOn (wedge H D U W) (Ico 0 T) :=
  ((h.cp.mul u.cw).sub (h.cw.mul u.cp)).mono Ico_subset_Icc_self

private lemma wedge_deriv (h : Adjoint T A C 0 H D) (u : Adjoint T A C 1 U W)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (wedge H D U W) (-(C t * H t)) t := by
  convert ((h.dp t ht).mul (u.dw t ht)).sub ((h.dw t ht).mul (u.dp t ht)) using 1
  · rfl
  ring

lemma slope_mono (k : Bounds T A C v) (h : Adjoint T A C 0 H D)
    (u : Adjoint T A C 1 U W) (m : Adjoint T A C 0 V P)
    (hT : H T = 0) (dT : D T = -1) (vT : V T = 1)
    (pos : ∀ t ∈ Ico 0 T, 0 < U t) (hp : ∀ t ∈ Ico 0 T, 0 < wedge H D U W t) :
    StrictMonoOn (fun t => wedge V P U W t / wedge H D U W t) (Ico 0 T) := by
  let f := fun t => C t * U t / (wedge H D U W t)^2
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun t => wedge V P U W t / wedge H D U W t) (f t) t := by
    have hu := Ioo_subset_Ico_self ht
    have one := Green.determinant k h m hu
    rw [zero_mul,hT,dT,vT] at one
    have unit : H t * P t - D t * V t = 1 := by linarith
    convert (wedge_deriv m u t ht).div (wedge_deriv h u t ht) (hp t hu).ne' using 1
    unfold f
    congr 1
    unfold wedge
    linarith only [congrArg (fun x => C t * U t * x) unit]
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := f) (convex_Ico 0 T)
    ((wedge_cont m u).div (wedge_cont h u) (fun t ht => (hp t ht).ne'))
  · rw [interior_Ico]
    exact fun _ ht => (df _ ht).hasDerivWithinAt
  rw [interior_Ico]
  intro t ht
  exact div_pos (mul_pos (k.cpos _ (Ioo_subset_Icc_self ht))
    (pos _ (Ioo_subset_Ico_self ht))) (pow_pos (hp _ (Ioo_subset_Ico_self ht)) _)

end HalfOrbit.Sign
