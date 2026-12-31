/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.SplitEuler
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The scale function and one split step

The function S(x) = ∫₀ˣ u² exp(u²) du solves ½ x² S'' = (x + x³) S'.
Along the cubic diffusion its expectation is stationary until exit. In the
logarithmic coordinate one split step has an additive Gaussian input, and
a capped version of S changes in expectation by at most a constant times h^(3/2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace GimleLean.Probability

/-- The scale function of dX = −(X + X³) dt + X dB, vanishing at zero. -/
noncomputable def cubicScale (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, u ^ 2 * Real.exp (u ^ 2)

theorem cubicScale_hasDerivAt (x : ℝ) :
    HasDerivAt cubicScale (x ^ 2 * Real.exp (x ^ 2)) x := by
  have hc : Continuous (fun u : ℝ => u ^ 2 * Real.exp (u ^ 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem cubicScale_continuous : Continuous cubicScale :=
  continuous_iff_continuousAt.mpr fun x => (cubicScale_hasDerivAt x).continuousAt

@[simp] theorem cubicScale_zero : cubicScale 0 = 0 := by simp [cubicScale]

theorem cubicScale_strictMono : StrictMonoOn cubicScale (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) cubicScale_continuous.continuousOn ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(cubicScale_hasDerivAt x).deriv]
  positivity

theorem cubicScale_pos {x : ℝ} (hx : 0 < x) : 0 < cubicScale x := by
  simpa using cubicScale_strictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx

theorem cubicScale_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cubicScale x ≤ cubicScale y :=
  cubicScale_strictMono.monotoneOn hx (hx.trans hxy) hxy

/-- The scale function frozen at the outer level R, and zero on the negative axis. -/
noncomputable def cappedScale (R x : ℝ) : ℝ := cubicScale (min (max x 0) R)

theorem cappedScale_measurable (R : ℝ) : Measurable (cappedScale R) :=
  cubicScale_continuous.measurable.comp (by fun_prop)

theorem cappedScale_nonneg {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : 0 ≤ cappedScale R x := by
  rw [← cubicScale_zero]
  exact cubicScale_mono le_rfl (le_min (le_max_right x 0) hR)

theorem cappedScale_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : cappedScale R x ≤ cubicScale R :=
  cubicScale_mono (le_min (le_max_right x 0) hR) (min_le_right _ _)

theorem cappedScale_mono {R : ℝ} (hR : 0 ≤ R) : Monotone (cappedScale R) := fun x _ h =>
  cubicScale_mono (le_min (le_max_right x 0) hR) (min_le_min_right _ (max_le_max_right _ h))

theorem cappedScale_eq {R x : ℝ} (hx : 0 ≤ x) (hR : x ≤ R) : cappedScale R x = cubicScale x := by
  unfold cappedScale
  rw [max_eq_left hx, min_eq_left hR]

/-- First derivative of S in the logarithmic coordinate. -/
private noncomputable def slope (z : ℝ) : ℝ := Real.exp z ^ 3 * Real.exp (Real.exp z ^ 2)

private theorem scale_exp_deriv (z : ℝ) :
    HasDerivAt (fun z => cubicScale (Real.exp z)) (slope z) z := by
  have h := (cubicScale_hasDerivAt (Real.exp z)).comp z (Real.hasDerivAt_exp z)
  refine h.congr_deriv ?_
  unfold slope
  ring

private theorem slope_deriv (z : ℝ) :
    HasDerivAt slope ((3 + 2 * Real.exp z ^ 2) * slope z) z := by
  have h := ((Real.hasDerivAt_exp z).fun_pow 3).fun_mul (((Real.hasDerivAt_exp z).fun_pow 2).exp)
  refine h.congr_deriv ?_
  unfold slope
  push_cast
  ring

private theorem slope_deriv₂ (z : ℝ) :
    HasDerivAt (fun z => (3 + 2 * Real.exp z ^ 2) * slope z)
      ((4 * Real.exp z ^ 2 + (3 + 2 * Real.exp z ^ 2) ^ 2) * slope z) z := by
  have h := ((((Real.hasDerivAt_exp z).fun_pow 2).const_mul 2).const_add 3).fun_mul (slope_deriv z)
  refine h.congr_deriv ?_
  push_cast
  ring

private theorem slope_pos (z : ℝ) : 0 < slope z := by unfold slope; positivity

private theorem slope_le {x R : ℝ} (h : Real.exp x ≤ R) : slope x ≤ R ^ 3 * Real.exp (R ^ 2) := by
  unfold slope
  have h2 := pow_le_pow_left₀ (Real.exp_pos x).le h 2
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos x).le h 3) (Real.exp_le_exp.mpr h2)
    (Real.exp_pos _).le (by have := (Real.exp_pos x).le.trans h; positivity)

/-- A cubic Taylor bound on a half-line from a bound on the third derivative. -/
private theorem taylor_cubic {F F₁ F₂ F₃ : ℝ → ℝ} {K c : ℝ}
    (h₀ : ∀ z, HasDerivAt F (F₁ z) z) (h₁ : ∀ z, HasDerivAt F₁ (F₂ z) z)
    (h₂ : ∀ z, HasDerivAt F₂ (F₃ z) z) (hK : ∀ z ≤ c, |F₃ z| ≤ K) {x y : ℝ}
    (hx : x ≤ c) (hy : y ≤ c) :
    |F y - F x - F₁ x * (y - x) - F₂ x * (y - x) ^ 2 / 2| ≤ K * |y - x| ^ 3 := by
  have hc (z) (hz : z ∈ Set.uIcc x y) : z ≤ c := hz.2.trans (max_le hx hy)
  have hd (z) (hz : z ∈ Set.uIcc x y) : |z - x| ≤ |y - x| := Set.abs_sub_left_of_mem_uIcc hz
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK x hx)
  have hsub (z) (hz : z ∈ Set.uIcc x y) : Set.uIcc x z ⊆ Set.uIcc x y :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc hz
  have b₂ (z) (hz : z ∈ Set.uIcc x y) : |F₂ z - F₂ x| ≤ K * |y - x| := by
    have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ => (h₂ w).hasDerivWithinAt) (fun w hw => hK w (hc w hw)) Set.left_mem_uIcc hz
    exact h.trans (mul_le_mul_of_nonneg_left (hd z hz) hK₀)
  have b₁ (z) (hz : z ∈ Set.uIcc x y) :
      |F₁ z - F₁ x - F₂ x * (z - x)| ≤ K * |y - x| ^ 2 := by
    have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w => F₁ w - F₁ x - F₂ x * (w - x)) (f' := fun w => F₂ w - F₂ x)
      (fun w _ => (((h₁ w).sub_const _).sub (((hasDerivAt_id w).sub_const x).const_mul (F₂ x))
        |>.congr_deriv (by simp)).hasDerivWithinAt) (fun w hw => b₂ w hw) Set.left_mem_uIcc hz
    simp only [sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hd z hz) (by positivity)).trans_eq (by ring))
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => F w - F x - F₁ x * (w - x) - F₂ x * (w - x) ^ 2 / 2)
    (f' := fun w => F₁ w - F₁ x - F₂ x * (w - x))
    (fun w _ => ((((h₀ w).sub_const _).sub (((hasDerivAt_id w).sub_const x).const_mul (F₁ x))).sub
      (((((hasDerivAt_id w).sub_const x).fun_pow 2).const_mul (F₂ x)).div_const 2)
        |>.congr_deriv (by simp; ring)).hasDerivWithinAt) (fun w hw => b₁ w hw)
        Set.left_mem_uIcc Set.right_mem_uIcc
  have hz : F x - F x - F₁ x * (x - x) - F₂ x * (x - x) ^ 2 / 2 = 0 := by ring
  rw [hz, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

/-- The capped scale function has a uniform cubic Taylor bound at every
state below r, for increments of any size. -/
private theorem capped_taylor {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ K, 0 ≤ K ∧ ∀ z, Real.exp z ≤ r → ∀ δ,
      |cappedScale R (Real.exp (z + δ)) - cubicScale (Real.exp z) - slope z * δ -
        (3 + 2 * Real.exp z ^ 2) * slope z * δ ^ 2 / 2| ≤ K * |δ| ^ 3 := by
  have hR₀ := hr.trans hR
  let s := R ^ 3 * Real.exp (R ^ 2)
  let K₀ := (4 * R ^ 2 + (3 + 2 * R ^ 2) ^ 2) * s
  let η := Real.log R - Real.log r
  have hη : 0 < η := sub_pos.mpr (Real.log_lt_log hr hR)
  have hs : 0 ≤ s := by unfold s; positivity
  let K₁ := cubicScale R / η ^ 3 + s / η ^ 2 + (3 + 2 * R ^ 2) * s / (2 * η)
  have hSR := (cubicScale_pos hR₀).le
  refine ⟨K₀ + K₁, by unfold K₀ K₁; positivity, ?_⟩
  intro z hz δ
  have hzR : Real.exp z ≤ R := hz.trans hR.le
  have hzl : z ≤ Real.log r := (Real.le_log_iff_exp_le hr).mpr hz
  by_cases hδ : z + δ ≤ Real.log R
  · have hy : Real.exp (z + δ) ≤ R := (Real.le_log_iff_exp_le hR₀).mp hδ
    rw [cappedScale_eq (Real.exp_pos _).le hy]
    have h := taylor_cubic (K := K₀) (c := Real.log R) scale_exp_deriv slope_deriv slope_deriv₂ ?_
      (hzl.trans (by linarith)) hδ
    · simp only [add_sub_cancel_left] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by unfold K₁; positivity))
        (by positivity))
    · intro w hw
      have hw' := (Real.le_log_iff_exp_le hR₀).mp hw
      have hp := slope_pos w
      rw [abs_of_nonneg (by positivity)]
      unfold K₀
      have := slope_le hw'
      gcongr
  · have hδη : η ≤ δ := by unfold η; linarith
    have hδ₀ : 0 < δ := hη.trans_le hδη
    have hU₀ := cappedScale_nonneg hR₀.le (Real.exp (z + δ))
    have hU₁ := cappedScale_le hR₀.le (Real.exp (z + δ))
    have hV₀ := (cubicScale_pos (Real.exp_pos z)).le
    have hV₁ := cubicScale_mono (Real.exp_pos z).le hzR
    have hp := slope_pos z
    have hsl := slope_le hzR
    have t₁ : cubicScale R ≤ cubicScale R / η ^ 3 * δ ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
    have t₂ : slope z * δ ≤ s / η ^ 2 * δ ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc slope z * δ * η ^ 2 ≤ s * δ * δ ^ 2 := by gcongr
        _ = _ := by ring
    have t₃ : (3 + 2 * Real.exp z ^ 2) * slope z * δ ^ 2 / 2 ≤
        (3 + 2 * R ^ 2) * s / (2 * η) * δ ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc (3 + 2 * Real.exp z ^ 2) * slope z * δ ^ 2 / 2 * (2 * η)
          ≤ (3 + 2 * R ^ 2) * s * δ ^ 2 / 2 * (2 * δ) := by gcongr
        _ = _ := by ring
    have p₂ : 0 ≤ slope z * δ := by positivity
    have p₃ : 0 ≤ (3 + 2 * Real.exp z ^ 2) * slope z * δ ^ 2 / 2 := by positivity
    have p₀ : 0 ≤ K₀ * δ ^ 3 := by unfold K₀; positivity
    rw [abs_of_pos hδ₀, abs_le]
    have hexp : (K₀ + K₁) * δ ^ 3 = K₀ * δ ^ 3 + cubicScale R / η ^ 3 * δ ^ 3 +
        s / η ^ 2 * δ ^ 3 + (3 + 2 * R ^ 2) * s / (2 * η) * δ ^ 3 := by unfold K₁; ring
    constructor <;> linarith

/-- Absolute third moment of a standard normal variable. -/
noncomputable def thirdMoment : ℝ := ∫ x, |x| ^ 3 ∂gaussianReal 0 1

private theorem gaussian_third (h : ℝ≥0) :
    Integrable (fun d => |d| ^ 3) (gaussianReal 0 h) ∧
      (∫ d, |d| ^ 3 ∂gaussianReal 0 h) = (h : ℝ) * √h * thirdMoment := by
  have hi : Integrable (fun d => |d| ^ 3) (gaussianReal 0 h) := by
    simpa using (memLp_id_gaussianReal' (μ := 0) (v := h) 3 (by norm_num)).integrable_norm_pow
      (by norm_num)
  refine ⟨hi, ?_⟩
  have hm : (gaussianReal 0 1).map (fun x => √(h : ℝ) * x) = gaussianReal 0 h := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [← hm, integral_map (by fun_prop) (by fun_prop), thirdMoment, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [show √(h : ℝ) ^ 3 = √(h : ℝ) ^ 2 * √h by ring, Real.sq_sqrt h.coe_nonneg]

private theorem thirdMoment_nonneg : 0 ≤ thirdMoment :=
  integral_nonneg fun _ => by positivity

/-- Below the level r the split step preserves positivity. -/
theorem splitStep_pos {r x d : ℝ} {h : ℝ≥0} (hx : 0 < x) (hxr : x < r) (hh : (h : ℝ) * r ^ 2 ≤ 1) :
    0 < splitStep (fun x => x ^ 3) h x d := by
  have h1 : (h : ℝ) * x ^ 2 < 1 ∨ (h : ℝ) = 0 := by
    rcases h.coe_nonneg.eq_or_lt with h0 | h0
    · exact .inr h0.symm
    · exact .inl ((mul_lt_mul_of_pos_left (by gcongr) h0).trans_le hh)
  have hpos : 0 < 1 - (h : ℝ) * x ^ 2 := by
    rcases h1 with h1 | h1
    · linarith
    · rw [h1]; norm_num
  have : splitStep (fun x => x ^ 3) h x d = x * (1 - h * x ^ 2) * dampedFactor h d := by
    unfold splitStep; ring
  rw [this]
  unfold dampedFactor geometricFactor
  positivity

private theorem log_one_sub_bounds {a : ℝ} (ha : a ≤ 1 / 2) :
    -a - 2 * a ^ 2 ≤ Real.log (1 - a) ∧ Real.log (1 - a) ≤ -a := by
  have hp : 0 < 1 - a := by linarith
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp),
    by linarith [Real.log_le_sub_one_of_pos hp]⟩
  rw [← sub_nonneg]
  have he : 1 - (1 - a)⁻¹ - (-a - 2 * a ^ 2) = a ^ 2 * (1 - 2 * a) / (1 - a) := by
    field_simp
    ring
  rw [he]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hp.le

/-- One split step changes the expected capped scale by O(h^(3/2)),
uniformly over all states between zero and r. -/
theorem capped_step {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ≥0, (h : ℝ) ≤ 1 → 2 * (h : ℝ) * r ^ 2 ≤ 1 → ∀ x, 0 < x → x < r →
      |(∫ d, cappedScale R (splitStep (fun x => x ^ 3) h x d) ∂gaussianReal 0 h) -
        cappedScale R x| ≤ C * ((h : ℝ) * √h) := by
  obtain ⟨K, hK, htay⟩ := capped_taylor hr hR
  let s := r ^ 3 * Real.exp (r ^ 2)
  let q := 3 / 2 + 2 * r ^ 2
  refine ⟨s * (2 * r ^ 4) + (3 + 2 * r ^ 2) * s * q ^ 2 / 2 + K * (4 * (q ^ 3 + thirdMoment)),
    by have := thirdMoment_nonneg; unfold s q; positivity, ?_⟩
  intro h h₁ hh x hx hxr
  have ht := h.coe_nonneg
  set t : ℝ := (h : ℝ) with htdef
  let a := t * x ^ 2
  have hx2 : x ^ 2 ≤ r ^ 2 := by gcongr
  have ha₀ : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ 1 / 2 := by
    have : t * x ^ 2 ≤ t * r ^ 2 := by gcongr
    unfold a; linarith
  obtain ⟨hlogl, hlogu⟩ := log_one_sub_bounds ha
  let z := Real.log x
  have hz : Real.exp z = x := Real.exp_log hx
  let m := Real.log (1 - a) - 3 * t / 2
  let e := Real.log (1 - a) + a
  have he : |e| ≤ 2 * r ^ 4 * t ^ 2 := by
    have : a ^ 2 ≤ r ^ 4 * t ^ 2 := by
      unfold a
      calc (t * x ^ 2) ^ 2 ≤ (t * r ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
    rw [abs_le]
    unfold e
    constructor <;> nlinarith
  have hm : |m| ≤ q * t := by
    have : a ≤ r ^ 2 * t := by unfold a; nlinarith
    have : a ^ 2 ≤ a / 2 := by nlinarith
    rw [abs_le]
    unfold m q
    constructor <;> nlinarith
  have hstep (d : ℝ) : splitStep (fun x => x ^ 3) h x d = Real.exp (z + (m + d)) := by
    unfold splitStep dampedFactor geometricFactor m
    rw [show z + (Real.log (1 - a) - 3 * t / 2 + d) =
      z + Real.log (1 - a) + (d - 3 * t / 2) by ring, Real.exp_add, Real.exp_add, hz,
      Real.exp_log (by linarith)]
    simp only [← Real.exp_add]
    rw [show x - (h : ℝ) * x ^ 3 = x * (1 - a) by unfold a; ring]
    congr 2
    ring
  have hlaw := Stepped.gaussian_twoMoment h
  obtain ⟨h3i, h3⟩ := gaussian_third h
  let A := slope z
  let D := (3 + 2 * x ^ 2) * A
  have hA₀ : 0 < A := slope_pos z
  have hA : A ≤ s := slope_le (by rw [hz]; exact hxr.le)
  have hVi : Integrable (fun d => cappedScale R (Real.exp (z + (m + d)))) (gaussianReal 0 h) := by
    refine Integrable.of_bound ((cappedScale_measurable R).comp (by fun_prop)).aestronglyMeasurable
      (cubicScale R) (ae_of_all _ fun d => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cappedScale_nonneg (hr.trans hR).le _)]
    exact cappedScale_le (hr.trans hR).le _
  let L := fun d : ℝ => cubicScale x + A * (m + d) + D * (m + d) ^ 2 / 2
  have hLid (d : ℝ) : L d = (cubicScale x + A * m + D * m ^ 2 / 2) + (A + D * m) * d +
      D / 2 * d ^ 2 := by unfold L; ring
  have hLi : Integrable L (gaussianReal 0 h) := by
    simp only [funext hLid]
    exact ((integrable_const _).add (hlaw.integrable_id.const_mul _)).add
      (hlaw.integrable_sq.const_mul _)
  have hL : ∫ d, L d ∂gaussianReal 0 h = cubicScale x + A * m + D * m ^ 2 / 2 + D / 2 * t := by
    simp only [hLid]
    have hc : Integrable (fun _ : ℝ => cubicScale x + A * m + D * m ^ 2 / 2) (gaussianReal 0 h) :=
      integrable_const _
    have hl := hlaw.integrable_id.const_mul (A + D * m)
    rw [integral_add (hc.fun_add hl) (hlaw.integrable_sq.const_mul _), integral_add hc hl,
      integral_const_mul, integral_const_mul, hlaw.mean, hlaw.second, integral_const,
      probReal_univ, one_smul, mul_zero, add_zero]
  have hrem : |(∫ d, cappedScale R (Real.exp (z + (m + d))) ∂gaussianReal 0 h) -
      ∫ d, L d ∂gaussianReal 0 h| ≤ K * (4 * (|m| ^ 3 + t * √t * thirdMoment)) := by
    rw [← integral_sub hVi hLi]
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ d, K * (4 * (|m| ^ 3 + |d| ^ 3)) ∂gaussianReal 0 h := by
          refine integral_mono (hVi.sub hLi).abs
            ((((integrable_const _).add h3i).const_mul _).const_mul _) fun d => ?_
          have h := htay z (by rw [hz]; exact hxr.le) (m + d)
          rw [hz] at h
          have h' : |m + d| ^ 3 ≤ 4 * (|m| ^ 3 + |d| ^ 3) := by
            have := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le m d) 3
            have := abs_nonneg m
            have := abs_nonneg d
            nlinarith [mul_nonneg (add_nonneg (abs_nonneg m) (abs_nonneg d)) (sq_nonneg (|m| - |d|))]
          refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left h' hK))
          congr 1
          unfold L D A
          ring
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) h3i, h3,
            integral_const, probReal_univ, one_smul]
  simp only [hstep, cappedScale_eq hx.le (hxr.trans hR).le]
  have hst : 0 ≤ √t := Real.sqrt_nonneg t
  have htt : t ^ 2 ≤ t * √t := by
    have := Real.sqrt_le_sqrt h₁
    have h2 := Real.mul_self_sqrt ht
    rw [Real.sqrt_one] at this
    have : t ≤ √t := by nlinarith
    nlinarith
  have hmain : A * m + D * m ^ 2 / 2 + D / 2 * t = A * e + D * m ^ 2 / 2 := by
    unfold D m e a
    ring
  have b₁ : |A * e| ≤ s * (2 * r ^ 4) * (t * √t) := by
    rw [abs_mul, abs_of_pos hA₀]
    calc A * |e| ≤ s * (2 * r ^ 4 * t ^ 2) := by gcongr
      _ = s * (2 * r ^ 4) * t ^ 2 := by ring
      _ ≤ _ := by have : 0 ≤ s := hA₀.le.trans hA
                  gcongr
  have b₂ : |D * m ^ 2 / 2| ≤ (3 + 2 * r ^ 2) * s * q ^ 2 / 2 * (t * √t) := by
    have hs : 0 ≤ s := hA₀.le.trans hA
    have hm2 : m ^ 2 ≤ q ^ 2 * t ^ 2 := by
      rw [← sq_abs, ← mul_pow]; gcongr
    rw [abs_of_nonneg (by unfold D; positivity)]
    calc D * m ^ 2 / 2 ≤ ((3 + 2 * r ^ 2) * s) * (q ^ 2 * t ^ 2) / 2 := by unfold D; gcongr
      _ = (3 + 2 * r ^ 2) * s * q ^ 2 / 2 * t ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b₃ : |m| ^ 3 ≤ q ^ 3 * (t * √t) := by
    calc |m| ^ 3 ≤ (q * t) ^ 3 := by gcongr
      _ = q ^ 3 * (t ^ 2 * t) := by ring
      _ ≤ q ^ 3 * (t * √t * 1) := by
        have : 0 ≤ q := by unfold q; positivity
        gcongr
      _ = _ := by ring
  have b₄ := mul_le_mul_of_nonneg_left b₃ (by positivity : 0 ≤ K * 4)
  rw [abs_le] at hrem b₁ b₂ ⊢
  rw [hL] at hrem
  obtain ⟨u₁, v₁⟩ := hrem
  obtain ⟨u₂, v₂⟩ := b₁
  obtain ⟨u₃, v₃⟩ := b₂
  constructor <;> linarith

end GimleLean.Probability
