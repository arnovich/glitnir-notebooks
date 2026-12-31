import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The derivative determining the maximum of the angular lag quotient. -/

noncomputable section
namespace FullOrbit.Lag
open Real Set

/-- Numerator of the normalized slope along the maximizing curve. -/
def N (t : ℝ) : ℝ :=
  π*t*(1+t^2)*cos (π*t/2) + (1-t^2)*sin (π*t/2)

def slope (t : ℝ) : ℝ := N t ^ 2 / ((π*t)^2*(1-t^2))

private def rate (t : ℝ) : ℝ :=
  π*(3+5*t^2)/2*cos (π*t/2) - t*(2+π^2*(1+t^2)/2)*sin (π*t/2)

private lemma chord (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    cos (π*t/2) ≤ 1 - t^2 := by
  have p := pi_pos
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π by exact ⟨le_rfl,p.le⟩)
    (show π/4 ∈ Icc 0 π by constructor <;> linarith)
    (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,sin_zero,sin_pi_div_four] at h
  have hn := ht.1
  have u := pow_le_pow_left₀ (by positivity) h 2
  rw [sin_sq_eq_half_sub,show 2*(t*(π/4)) = π*t/2 by ring,mul_pow,div_pow,
    Real.sq_sqrt (by norm_num)] at u
  linarith

private lemma dN (t : ℝ) : HasDerivAt N (rate t) t := by
  have x := hasDerivAt_id' t
  have z := (x.const_mul π).div_const 2
  convert ((((x.const_mul π).mul ((x.pow 2).const_add 1)).mul z.cos).add
    (((x.pow 2).const_sub 1).mul z.sin)) using 1
  · rfl
  unfold rate
  dsimp
  ring

private lemma numerator (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    t*(1-t^2)*rate t - (1-2*t^2)*N t ≤ 0 := by
  have ht := h.1
  have h1 := h.2
  have ht2 : t^2 < 1 := by nlinarith
  have hpi : 9 ≤ π^2 := by nlinarith [pi_gt_three]
  have hpi' : π^2 ≤ 12 := by nlinarith [pi_lt_d2,pi_pos]
  have hs : π*t/2*(1-t^2/2) ≤ sin (π*t/2) := by
    refine le_trans ?_ (sin_ge_sub_cube (by positivity))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpi') (show 0 ≤ π*t^3 by positivity)]
  have he : 1+4*t^2-t^4 ≤ (1-t^2/2)*(1+π^2*t^2*(1+t^2)/2) := by
    have m : 0 ≤ (1-t^2/2)*t^2*(1+t^2) := by
      have : 0 ≤ 1-t^2/2 := by linarith
      positivity
    nlinarith only [mul_nonneg m (sub_nonneg.mpr hpi),
      mul_nonneg (sq_nonneg (t^2)) (show 0 ≤ 13-9*t^2 by linarith)]
  have hh : 0 ≤ 1+4*t^2-t^4 := by nlinarith [sq_nonneg (t^2-1)]
  have hp := sub_nonneg.mpr ht2.le
  have v := calc
    π*t/2*(1+4*t^2-t^4)*cos (π*t/2)
      ≤ π*t/2*(1+4*t^2-t^4)*(1-t^2) :=
        mul_le_mul_of_nonneg_left (chord t h) (by positivity)
    _ ≤ π*t/2*((1-t^2/2)*(1+π^2*t^2*(1+t^2)/2))*(1-t^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hp
    _ = π*t/2*(1-t^2/2)*((1-t^2)*(1+π^2*t^2*(1+t^2)/2)) := by ring
    _ ≤ sin (π*t/2)*((1-t^2)*(1+π^2*t^2*(1+t^2)/2)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
  unfold N rate
  linarith only [v]

private lemma falling (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    ∃ a : ℝ, HasDerivAt slope a t ∧ a ≤ 0 := by
  have ht := h.1
  have ht1 := h.2
  have hp : 0 < 1-t^2 := by nlinarith
  have p := pi_pos
  have hg : 0 < π*t/2 := by positivity
  have hl : π*t/2 < π/2 := by nlinarith
  have nn : 0 ≤ N t := by
    have := Real.sin_pos_of_pos_of_lt_pi hg (by linarith)
    have := Real.cos_pos_of_mem_Ioo (show π*t/2 ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,hl⟩)
    unfold N
    positivity
  have x := hasDerivAt_id' t
  refine ⟨_, ((dN t).pow 2).div (((x.const_mul π).pow 2).mul ((x.pow 2).const_sub 1))
    (by dsimp; positivity), ?_⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have w := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*π^2*t*N t by positivity) (numerator t h)
  dsimp
  linarith only [w]

lemma slope_antitone : AntitoneOn slope (Ioo (0:ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · exact fun t ht => (falling t ht).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun t ht => (falling t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨_,a,b⟩ := falling t (interior_subset ht)
  rwa [a.deriv]

end FullOrbit.Lag
