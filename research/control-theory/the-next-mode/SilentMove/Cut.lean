import SilentMove.Compare
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The sublevel test

Approximate a strict inequality from its open side. This avoids any
zero-set assumption at the threshold. -/

noncomputable section
namespace CircleGate
open Real MeasureTheory Set Filter
open scoped Topology

def clip (c : ℝ) (n : ℕ) (x : ℝ) := min 1 (max 0 ((c-x)*n))
def under (c x : ℝ) : ℝ := if x < c then 1 else 0
def cut (f : ℝ → ℂ) (c t : ℝ) := under c (f t).re

theorem clip_limit (c x : ℝ) :
    Tendsto (fun n : ℕ => clip c n x) atTop (𝓝 (under c x)) := by
  apply tendsto_nhds_of_eventually_eq
  by_cases h : x < c
  · have H := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr h)
    filter_upwards [H.eventually (eventually_ge_atTop (1:ℝ))] with n hn
    simpa [clip,under,h] using hn
  · filter_upwards with n
    have H := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h))
      (Nat.cast_nonneg (α := ℝ) n)
    simp [clip,under,h,max_eq_left H]

theorem approximants (c : ℝ) :
    ∃ p : ℕ → Polynomial ℝ, ∀ x ∈ Icc (-1:ℝ) 1,
      (∀ n, |(p n).eval x| ≤ 2) ∧ Tendsto (fun n => (p n).eval x) atTop (𝓝 (under c x)) := by
  have hc (n : ℕ) : Continuous (clip c n) := by unfold clip; fun_prop
  choose p hp using fun n : ℕ => exists_polynomial_near_of_continuousOn (-1) 1 (clip c n)
    (hc n).continuousOn (1/(n+1)) (by positivity)
  refine ⟨p,fun x hx => ⟨?_,?_⟩⟩
  · intro n
    have h := abs_lt.mp (hp n x hx)
    have h' : (1:ℝ)/(n+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    have hu : 0 ≤ clip c n x := le_min zero_le_one (le_max_left _ _)
    have hv : clip c n x ≤ 1 := min_le_left _ _
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  · have hu : Tendsto (fun n => (p n).eval x - clip c n x) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by rw [sub_zero, Real.norm_eq_abs]; exact (hp n x hx).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using hu.add (clip_limit c x)

theorem cut_transfer {f g : ℝ → ℂ} (hf : Continuous f) (hu : ∀ t, ‖f t‖ = 1)
    (hg : Continuous g) (hv : ∀ t, ‖g t‖ = 1) {j l : ℕ} {a : ℝ}
    (h : ∀ k, coef (wave f k) j = a * coef (wave g k) l) (c : ℝ) :
    coef (cut f c) j = a * coef (cut g c) l := by
  obtain ⟨p,hp⟩ := approximants c
  have L {v : ℝ → ℂ} (hc : Continuous v) (hw : ∀ t, ‖v t‖ = 1) (k : ℕ) :
      Tendsto (fun n => coef (fun t => (p n).eval (v t).re) k) atTop
        (𝓝 (coef (cut v c) k)) := by
    have he (t : ℝ) : (v t).re ∈ Icc (-1:ℝ) 1 :=
      abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (hw t))
    unfold coef
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
    · filter_upwards with n
      have hh : Continuous (fun t => (p n).eval (v t).re) :=
        (p n).continuous.comp (Complex.continuous_re.comp hc)
      exact (hh.mul (show Continuous (fun t : ℝ => cos (k*t)) by fun_prop)).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with t _
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _) |>.trans
        ((hp _ (he t)).1 n)
    · exact intervalIntegrable_const
    · filter_upwards with t _
      exact ((hp _ (he t)).2).mul_const _
  have hx := L hf hu j
  simp_rw [poly_transfer hf hu hg hv h] at hx
  exact tendsto_nhds_unique hx ((L hg hv l).const_mul a)

end CircleGate
