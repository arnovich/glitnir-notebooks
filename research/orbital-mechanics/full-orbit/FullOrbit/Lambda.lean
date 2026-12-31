import FullOrbit.LambdaMoment
import FullOrbit.VolterraSeparation

/-! The finite-parameter test for a return to a double zero.
Pointwise estimates can use different weights for the two integrals. -/
noncomputable section
namespace FullOrbit
open Set Real Chord MeasureTheory Lambda

variable {L t s u w : ℝ} {X Y : Arc L}

/-- A certificate at a single angular deadline. The common constant w
bounds the time-budget contribution of the excess over the circular orbit. -/
structure LambdaTest (X Y : Arc L) (t u w : ℝ) : Prop where
  excess : (∫ s in (0:ℝ)..t, D X Y s-2) ≤ 2*w
  pos : 0 < wave u t
  first : (∫ s in (0:ℝ)..t, integrand X Y t u ker s) < wave u t
  second : (∫ s in (0:ℝ)..t, integrand X Y t u area s) ≤ margin u w t

def LambdaBound (X Y : Arc L) : Prop :=
  ∀ t ∈ Ioc 0 L, ∃ u w, LambdaTest X Y t u w

namespace Lambda
variable (T : Test (field X Y))

def coeff (T : Test (field X Y)) (u t : ℝ) :=
  T.j 0 + T.b*(pressure X Y u t / wave u t)

lemma pointwise (h : L < 2*π) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Ioc 0 L) (k : T.k 0 = 0) (v : T.v 0 = 0)
    (nn : ∀ s ∈ Ioc 0 t, 0 ≤ T.k s) (hb : 0 ≤ T.b)
    (hu : 0 < wave u t) (hs : s ∈ Ioo 0 t) :
    wave u (t-s)*source T s + T.b*(wave u (t-s)*D X Y s) ≤
      coeff T u t * integrand X Y t u ker s +
      (2*T.b) * integrand X Y t u area s := by
  have hn := gain_nonneg X Y s ⟨hs.1,hs.2.trans_le ht.2⟩
  have hk := nn s (Ioo_subset_Ioc_self hs)
  unfold source integrand
  rcases le_or_gt (wave u (t-s)) 0 with he|he
  · rw [plus,max_eq_right he]
    linarith only [mul_nonpos_of_nonpos_of_nonneg he (mul_nonneg hn hk)]
  rw [plus,max_eq_left he.le]
  have up := upper (X := X) (Y := Y) h ht (Ioo_subset_Icc_self hs) hu he
  have le := (test_le T hm ht k v nn (Ioo_subset_Icc_self hs)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left up hb) _)
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left le (mul_nonneg he.le hn)]

theorem excludes_clamp (h : L < 2*π) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Ioc 0 L) (test : LambdaTest X Y t u w)
    (k : T.k 0 = 0) (v : T.v 0 = 0) (j : 0 < T.j 0) (kt : T.k t = 0) (vt : T.v t = 0)
    (nn : ∀ s ∈ Ioc 0 t, 0 ≤ T.k s) : False := by
  have hb := param_nonneg T h hm ht k v kt vt nn
  have hp := test.pos
  have cp : 0 < coeff T u t := add_pos_of_pos_of_nonneg j
    (mul_nonneg hb (div_nonneg (press_nn X Y u (Ioc_subset_Icc_self ht)) hp.le))
  have cf : Continuous (fun s => wave u (t-s)) := (cwave u).comp (by fun_prop)
  have i₁ := (iSource T hm (Ioc_subset_Icc_self ht)).continuousOn_mul cf.continuousOn
  have i₂ := (((cD X Y).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1.le).continuousOn_mul cf.continuousOn
  have i₃ := integrable hm ht u cker
  have i₄ := integrable hm ht u carea
  have step : moment t (fun s => wave u (t-s)) (source T) +
      T.b * moment t (fun s => wave u (t-s)) (D X Y) ≤
      coeff T u t * (∫ s in (0:ℝ)..t, integrand X Y t u ker s) +
        2*T.b * (∫ s in (0:ℝ)..t, integrand X Y t u area s) := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add i₁ (i₂.const_mul _),
      ← intervalIntegral.integral_add (i₃.const_mul _) (i₄.const_mul _)]
    exact intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le
      (i₁.add (i₂.const_mul _)) ((i₃.const_mul _).add (i₄.const_mul _))
      (fun s hs => pointwise T h hm ht k v nn hb hp hs)
  rw [filtered_moment T hm ht k v kt vt] at step
  have strict := step.trans_lt (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left test.first cp)
    (mul_le_mul_of_nonneg_left test.second (by positivity)))
  have eq : coeff T u t * wave u t = T.j 0*wave u t + T.b*pressure X Y u t := by
    unfold coeff
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
  linarith only [strict,eq,mul_le_mul_of_nonneg_left (lower ht u test.excess) hb]

end Lambda

theorem separated_of_lambda (h : L < 2 * π)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (p : TripleBound X Y) (q : LambdaBound X Y) : Separated (field X Y) := by
  apply separated_of_no_clamp h hm p
  intro T x hx
  obtain ⟨_,_,test⟩ := q x hx
  exact excludes_clamp T h hm hx test

end FullOrbit
