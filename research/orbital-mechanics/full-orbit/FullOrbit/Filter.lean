import FullOrbit.FilterCurve
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# An analytic angular lag estimate

This estimate bounds the quotient in the radius test without a numerical
optimization over earlier mass-loss times.
-/

noncomputable section
namespace FullOrbit
open Set Real

namespace Lag

private lemma location {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hu' : u + π*t ≤ 2*π) (he : G t * H u = C t * sin u) :
    t ≤ 1 ∧ u = U t := by
  have p := pi_pos
  have hs : 0 < sin (u/2) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [mul_pos p ht])
  have hc : 0 < C t := by unfold C; positivity
  have ty : t ≤ 1 := by
    by_contra! h
    have hg : G t < 0 := by
      unfold G
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have hsin := Real.sin_pos_of_pos_of_lt_pi hu (by nlinarith)
    rw [half] at he
    exact (ne_of_lt ((mul_neg_of_neg_of_pos hg (show 0 < 2*sin (u/2)^2 by positivity)).trans
      (mul_pos hc hsin))) he
  have hu2 : u/2 < π := by nlinarith
  have hcos : cos (u/2) = B t * sin (u/2) := by
    rw [← factor t ht,half,show sin u = 2*sin (u/2)*cos (u/2) by
      rw [← sin_two_mul,show 2*(u/2)=u by ring]] at he
    apply mul_left_cancel₀ (show 2*C t*sin (u/2) ≠ 0 by positivity)
    linarith only [he]
  have htan : tan (π/2-u/2) = B t := by
    rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,hcos]
    exact mul_div_cancel_right₀ _ hs.ne'
  refine ⟨ty,?_⟩
  unfold U
  rw [← htan, arctan_tan (by linarith) (by linarith)]
  ring

private lemma stationary (d t : ℝ)
    (hm : IsLocalMax (fun x => C x * H (d-π*x)) t) :
    G t * H (d-π*t) = C t * sin (d-π*t) := by
  have x := ((hasDerivAt_id' t).const_mul π).const_sub d
  have hz := hm.hasDerivAt_eq_zero ((dC t).mul (x.cos.const_sub 1))
  apply mul_left_cancel₀ pi_pos.ne'
  unfold H at hz ⊢
  linarith only [hz]

lemma envelope {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 2*π) (ht : t ∈ Icc 0 (d/π)) :
    C t * H (d-π*t) ≤ d - sin d := by
  have hcont : ContinuousOn (fun x => C x * H (d-π*x)) (Icc 0 (d/π)) := by
    apply Continuous.continuousOn
    unfold C H
    fun_prop (disch := intros; positivity)
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hcont
  refine (hmax ht).trans ?_
  dsimp
  rcases hz.1.eq_or_lt with he|ha
  · rw [← he]
    simpa [C] using sub_nonneg.mpr (Real.sin_le hd.le)
  rcases hz.2.eq_or_lt with he|hb
  · rw [he, mul_div_cancel₀ _ pi_pos.ne']
    simpa [H] using sub_nonneg.mpr (Real.sin_le hd.le)
  have he := stationary d z (hmax.isLocalMax (Icc_mem_nhds ha hb))
  have hu : 0 < d-π*z := by
    have hh := (lt_div_iff₀ pi_pos).mp hb
    linarith
  obtain ⟨ht1,heq⟩ := location ha hu (by linarith) he
  have r := curve_nonneg z ⟨ha,ht1⟩
  unfold E at r
  rw [← heq, sub_add_cancel] at r
  linarith

end Lag

theorem lag_quotient {u l : ℝ} (hu : 0 ≤ u) (hl : 0 < l) (h : u + l ≤ 2 * π) :
    2 * π^2 * l * (1 - cos u) ≤ (π^2 + l^2) * (u + l - sin (u + l)) := by
  have hlag : l/π ∈ Icc 0 ((u+l)/π) :=
    ⟨by positivity,div_le_div_of_nonneg_right (by linarith) pi_pos.le⟩
  have hh := Lag.envelope (by positivity) h hlag
  rw [mul_div_cancel₀ _ pi_pos.ne', add_sub_cancel_right] at hh
  have eq : Lag.C (l/π) = 2*π^2*l/(π^2+l^2) := by
    unfold Lag.C
    field_simp
  rw [eq,Lag.H,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  linarith only [hh]

end FullOrbit
