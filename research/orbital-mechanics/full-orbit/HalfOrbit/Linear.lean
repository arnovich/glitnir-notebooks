import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OrbitLoss.Model

/-!
# The scalar linear terminal problem

First clip both coordinates and use the bounded field to run Picard's
theorem on the whole interval. A weighted energy shows that the solution
never encounters the cutoff.
-/

noncomputable section
namespace HalfOrbit
open Set Real

namespace Cutoff

def clip (R x : ℝ) : ℝ := max (min x R) (-R)

lemma fixed {x R : ℝ} (h : |x| ≤ R) : clip R x = x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [clip,min_eq_left hu,max_eq_left hl]

lemma bound {R : ℝ} (hr : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R :=
  abs_le.mpr ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith)⟩

lemma lip (R x y : ℝ) : |clip R x - clip R y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa using abs_min_sub_min_le_max x R y R

lemma contract {R : ℝ} (hr : 0 ≤ R) (x : ℝ) : |clip R x| ≤ |x| := by
  have hh := lip R x 0
  rwa [fixed (by simpa using hr : |(0 : ℝ)| ≤ R),sub_zero,sub_zero] at hh

def field (R : ℝ) (A C : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (clip R z.2, C t - A t * clip R z.1)

variable {A C : ℝ → ℝ} {R t : ℝ}

lemma bounded (hr : 0 ≤ R) (ha : |A t| ≤ 3) (hc : |C t| ≤ 2) (z : ℝ × ℝ) :
    ‖field R A C t z‖ ≤ 2 + 3*R := by
  rw [field,Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs,max_le_iff]
  constructor
  · linarith [bound hr z.2]
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hc (mul_le_mul ha (bound hr z.1) (abs_nonneg _) (by norm_num))

lemma regular (R : ℝ) (ha : |A t| ≤ 3) (C : ℝ → ℝ) :
    LipschitzWith 3 (field R A C t) := by
  apply LipschitzWith.of_dist_le_mul
  intro z y
  let D := dist z y
  have hD : 0 ≤ D := dist_nonneg
  have hh : |z.1-y.1| ≤ D ∧ |z.2-y.2| ≤ D := by
    simp [D,Prod.dist_eq,Real.dist_eq]
  change dist (field R A C t z) (field R A C t y) ≤ _ * D
  rw [field, field,Prod.dist_eq, Real.dist_eq,Real.dist_eq,max_le_iff]
  norm_num only [NNReal.coe_ofNat]
  constructor
  · exact (lip _ _ _).trans (by linarith [hh.2])
  · rw [sub_sub_sub_cancel_left,abs_sub_comm,← mul_sub,abs_mul]
    exact mul_le_mul ha ((lip _ _ _).trans hh.1) (abs_nonneg _) (by norm_num)

/-- A lower bound for the derivative of the weighted energy after
removing the common positive exponential. -/
lemma balance (hr : 0 ≤ R) {a c : ℝ} (ha : |a| ≤ 3) (hc : |c| ≤ 2) (w v : ℝ) :
    0 ≤ 10*(1+w^2+v^2) + 2*w*clip R v + 2*v*(c - a*clip R w) := by
  have hx : |a*clip R w| ≤ 3*|w| := by
    rw [abs_mul]
    exact mul_le_mul ha (contract hr w) (abs_nonneg _) (by norm_num)
  have he : (a*clip R w)^2 ≤ 9*w^2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,mul_pow (3:ℝ),sq_abs] at hu
    norm_num at hu
    exact hu
  have hv := pow_le_pow_left₀ (abs_nonneg _) (contract hr v) 2
  have hu := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,sq_abs] at hv
  rw [sq_abs] at hu
  nlinarith only [he,hv,hu,sq_nonneg (w+clip R v),sq_nonneg (v+c),
    sq_nonneg (v - a*clip R w),sq_nonneg v]

variable {T : ℝ} {w v : ℝ → ℝ}

lemma solve (ht : 0 ≤ T) (ca : ContinuousOn A (Icc 0 T)) (cc : ContinuousOn C (Icc 0 T))
    (ba : ∀ t ∈ Icc 0 T, |A t| ≤ 3) (bc : ∀ t ∈ Icc 0 T, |C t| ≤ 2)
    (x p : ℝ) (hr : 0 ≤ R) :
    ∃ w v : ℝ → ℝ, w T = x ∧ v T = p ∧ ContinuousOn w (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt w (clip R (v t)) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt v (C t - A t * clip R (w t)) t) := by
  let last : Icc 0 T := ⟨T, right_mem_Icc.mpr ht⟩
  let M := 2+3*R
  have hm : 0 ≤ M := by unfold M; positivity
  have pic : IsPicardLindelof (field R A C) last (x,p)
      ⟨M*T,by positivity⟩ 0 ⟨M,hm⟩ 3 := {
    lipschitzOnWith := fun t h => (regular R (ba t h) C).lipschitzOnWith
    continuousOn := by
      intro z _
      exact continuousOn_const.prodMk (cc.sub (ca.mul continuousOn_const))
    norm_le := fun t h z _ => bounded hr (ba t h) (bc t h) z
    mul_max_le := by
      norm_num [last,max_eq_right ht]
      exact le_rfl
  }
  obtain ⟨Z,h₀,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change Z T = (x,p) at h₀
  have cz : ContinuousOn Z (Icc 0 T) := fun t h => (hd t h).continuousWithinAt
  have de (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt Z (field R A C t (Z t)) t :=
    (hd t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  refine ⟨fun t => (Z t).1,fun t => (Z t).2,by simp [h₀],by simp [h₀],cz.fst,cz.snd,?_,?_⟩
  · intro t h
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (de t h)
  intro t h
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (de t h)

lemma energy (ba : ∀ t ∈ Icc 0 T, |A t| ≤ 3) (bc : ∀ t ∈ Icc 0 T, |C t| ≤ 2)
    (hr : 0 ≤ R) (cw : ContinuousOn w (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T))
    (dw : ∀ t ∈ Ioo 0 T, HasDerivAt w (clip R (v t)) t)
    (dv : ∀ t ∈ Ioo 0 T, HasDerivAt v (C t - A t * clip R (w t)) t) :
    MonotoneOn (fun t => exp (10*t) * (1+(w t)^2+(v t)^2)) (Icc 0 T) := by
  let g := fun t => exp (10*t) * (10*(1+(w t)^2+(v t)^2) + 2*w t*clip R (v t) +
    2*v t*(C t - A t * clip R (w t)))
  apply OrbitLoss.rising (g := g)
  · exact (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_const.add (cw.pow 2)).add (cv.pow 2))
  · intro t ht
    convert (((hasDerivAt_id' t).const_mul 10).exp).mul
      ((((dw t ht).pow 2).const_add 1).add ((dv t ht).pow 2)) using 1
    norm_num [g]
    ring
  intro t ht
  have hh := Ioo_subset_Icc_self ht
  exact mul_nonneg (exp_pos _).le (balance hr (ba t hh) (bc t hh) _ _)

end Cutoff

/-- A terminal solution of w'' + A w = C on the full observation interval. -/
theorem linear_exists {T : ℝ} {A C : ℝ → ℝ} (ht : 0 ≤ T)
    (ca : ContinuousOn A (Icc 0 T)) (cc : ContinuousOn C (Icc 0 T))
    (ba : ∀ t ∈ Icc 0 T, |A t| ≤ 3) (bc : ∀ t ∈ Icc 0 T, |C t| ≤ 2)
    (x p : ℝ) (hx : |x| ≤ 1) (hp : |p| ≤ 1) :
    ∃ w v : ℝ → ℝ, w T = x ∧ v T = p ∧ ContinuousOn w (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt w (v t) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt v (C t - A t*w t) t) := by
  let R := exp (10*T) * 3
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨w,v,h₁,h₂,cw,cv,dw,dv⟩ := Cutoff.solve ht ca cc ba bc x p hr
  have he := Cutoff.energy ba bc hr cw cv dw dv
  have limit (t : ℝ) (h : t ∈ Ioo 0 T) : |w t| ≤ R ∧ |v t| ≤ R := by
    have hu := he (Ioo_subset_Icc_self h) (right_mem_Icc.mpr ht) h.2.le
    simp only [h₁,h₂] at hu
    have h₃ : 1 + x^2 + p^2 ≤ 3 := by
      nlinarith [abs_le.mp hx,abs_le.mp hp]
    have h₄ : 1 + (w t)^2 + (v t)^2 ≤ R := by
      have hh : 1 ≤ exp (10*t) := Real.one_le_exp_iff.mpr (by linarith [h.1])
      exact (le_mul_of_one_le_left (by positivity) hh).trans
        (hu.trans (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le))
    constructor
    · nlinarith [sq_nonneg (|w t|-1),sq_abs (w t),sq_nonneg (v t),sq_nonneg (w t)]
    · nlinarith [sq_nonneg (|v t|-1),sq_abs (v t),sq_nonneg (w t),sq_nonneg (v t)]
  refine ⟨w,v,h₁,h₂,cw,cv,?_,?_⟩
  · intro t h
    simpa only [Cutoff.fixed (limit t h).2] using dw t h
  · intro t h
    simpa only [Cutoff.fixed (limit t h).1] using dv t h

end HalfOrbit
