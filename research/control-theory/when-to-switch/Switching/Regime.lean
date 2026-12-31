import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-! One stable regime: its exact motion and the sharp stretch it can cause.

Write `K` for the push. After a time `t` the worst growth factor of the distance from
rest is `exp (arsinh (K t / 2) - t)`. -/

namespace Switching
open Real Set Filter Topology

/-- One stable regime for t ≥ 0: `b` decays, and `a` decays while `b` pushes it by `K`. -/
structure Leg (K : ℝ) (a b : ℝ → ℝ) : Prop where
  da : ∀ t ≥ 0, HasDerivWithinAt a (K * b t - a t) (Ici 0) t
  db : ∀ t ≥ 0, HasDerivWithinAt b (-b t) (Ici 0) t

theorem const_of_deriv {f : ℝ → ℝ} (h : ∀ t ≥ 0, HasDerivWithinAt f 0 (Ici 0) t) :
    ∀ t ≥ 0, f t = f 0 := by
  intro t ht
  refine constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => ((h s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (h s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩

/-- The exact motion of one regime. -/
theorem Leg.formula {K : ℝ} {a b : ℝ → ℝ} (h : Leg K a b) : ∀ t ≥ 0,
    a t = exp (-t) * (a 0 + K * t * b 0) ∧ b t = exp (-t) * b 0 := by
  have he (t : ℝ) : HasDerivWithinAt exp (exp t) (Ici 0) t := (hasDerivAt_exp t).hasDerivWithinAt
  have hb := const_of_deriv (f := fun t => exp t * b t) fun t ht =>
    ((he t).mul (h.db t ht)).congr_deriv (by ring)
  have ha := const_of_deriv (f := fun t => exp t * a t - K * t * (exp t * b t)) fun t ht =>
    (((he t).mul (h.da t ht)).sub ((((hasDerivWithinAt_id t _).const_mul K)).mul
      ((he t).mul (h.db t ht)))).congr_deriv (by simp; ring)
  intro t ht
  have e : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have hb' := hb t ht
  have ha' := ha t ht
  simp only [exp_zero, one_mul, mul_zero, zero_mul, sub_zero] at ha' hb'
  rw [hb'] at ha'
  exact ⟨by linear_combination exp (-t) * ha' - a t * e, by linear_combination exp (-t) * hb' - b t * e⟩

theorem leg_exists (K a₀ b₀ : ℝ) :
    Leg K (fun t => exp (-t) * (a₀ + K * t * b₀)) (fun t => exp (-t) * b₀) := by
  have he (t : ℝ) : HasDerivAt (fun t => exp (-t)) (-exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hl (t : ℝ) : HasDerivAt (fun t => a₀ + K * t * b₀) (K * b₀) t := by
    simpa using (((hasDerivAt_id t).const_mul K).mul_const b₀).const_add a₀
  exact ⟨fun t _ => ((he t).mul (hl t)).hasDerivWithinAt.congr_deriv (by ring),
    fun t _ => ((he t).mul_const b₀).hasDerivWithinAt.congr_deriv (by ring)⟩

/-- Each regime alone settles to zero, however large `K` is. -/
theorem Leg.settles {K : ℝ} {a b : ℝ → ℝ} (h : Leg K a b) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  have h0 : Tendsto (fun t => exp (-t)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun t => t * exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  constructor
  · have := (h0.mul_const (a 0)).add (h1.const_mul (K * b 0))
    simp only [zero_mul, mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(h.formula t ht).1]; ring
  · have := h0.mul_const (b 0)
    simp only [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(h.formula t ht).2]

/-- The sharp stretch of a shear by `s = 2 sinh α`. -/
theorem shear_stretch {α : ℝ} (hα : 0 ≤ α) (x y : ℝ) :
    (x + 2 * sinh α * y) ^ 2 + y ^ 2 ≤ exp (2 * α) * (x ^ 2 + y ^ 2) := by
  have e : exp α * exp (-α) = 1 := by rw [← exp_add]; simp
  have e2 : exp (2 * α) = exp α ^ 2 := by rw [← exp_nat_mul]; norm_num
  have hs : 0 ≤ sinh α := sinh_nonneg_iff.mpr hα
  have key : exp (2 * α) * (x ^ 2 + y ^ 2) - ((x + 2 * sinh α * y) ^ 2 + y ^ 2) =
      2 * sinh α * exp (-α) * (exp α * x - y) ^ 2 := by
    rw [e2, sinh_eq]
    have e' : exp (-α) = (exp α)⁻¹ := exp_neg α
    rw [e']
    field_simp
    ring
  nlinarith [show 0 ≤ 2 * sinh α * exp (-α) * (exp α * x - y) ^ 2 by positivity]

/-- The exponent of the worst stretch caused by the push during a time `t`. -/
noncomputable def stretch (K t : ℝ) : ℝ := arsinh (K * t / 2)

theorem stretch_nonneg {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) : 0 ≤ stretch K t :=
  arsinh_nonneg_iff.mpr (by positivity)

/-- One regime for a time `t` multiplies the size by at most e^(stretch − t). -/
theorem Leg.bound {K : ℝ} (hK : 0 ≤ K) {a b : ℝ → ℝ} (h : Leg K a b) {t : ℝ} (ht : 0 ≤ t) :
    a t ^ 2 + b t ^ 2 ≤ exp (2 * (stretch K t - t)) * (a 0 ^ 2 + b 0 ^ 2) := by
  have hs := shear_stretch (stretch_nonneg hK ht) (a 0) (b 0)
  rw [stretch, sinh_arsinh, ← stretch] at hs
  obtain ⟨h1, h2⟩ := h.formula t ht
  have e2 : exp (2 * (stretch K t - t)) = exp (-t) ^ 2 * exp (2 * stretch K t) := by
    rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [h1, h2, e2]
  calc _ = exp (-t) ^ 2 * ((a 0 + 2 * (K * t / 2) * b 0) ^ 2 + b 0 ^ 2) := by ring
    _ ≤ exp (-t) ^ 2 * (exp (2 * stretch K t) * (a 0 ^ 2 + b 0 ^ 2)) := by gcongr
    _ = _ := by ring

theorem sinh_strictConvex : StrictConvexOn ℝ (Ici 0) sinh := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) continuous_sinh.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  simpa using sinh_pos_iff.mpr hx

/-- `sinh` beats every line through the origin once it has caught it. -/
theorem sinh_scale {l α : ℝ} (hl : 1 ≤ l) (hα : 0 ≤ α) : l * sinh α ≤ sinh (l * α) := by
  have hl0 : 0 < l := by linarith
  have hm : l * α ∈ Ici (0:ℝ) := mem_Ici.mpr (by positivity)
  have h0 : (0:ℝ) ∈ Ici (0:ℝ) := mem_Ici.mpr le_rfl
  have hw : 0 ≤ 1 - 1 / l := by rw [sub_nonneg, div_le_one hl0]; exact hl
  have h := sinh_strictConvex.convexOn.2 hm h0 (by positivity : 0 ≤ 1 / l) hw (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sinh_zero] at h
  rw [show 1 / l * (l * α) = α by field_simp] at h
  calc l * sinh α ≤ l * (1 / l * sinh (l * α)) := by gcongr
    _ = _ := by field_simp

/-- Longer stays stretch less per unit time. -/
theorem stretch_rate {K τ t : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ) (ht : τ ≤ t) :
    stretch K t ≤ t / τ * stretch K τ := by
  have h := sinh_scale ((one_le_div hτ).mpr ht) (stretch_nonneg hK hτ.le)
  rw [stretch, ← arsinh_sinh (t / τ * stretch K τ), arsinh_le_arsinh]
  refine le_trans (le_of_eq ?_) h
  rw [stretch, sinh_arsinh]
  field_simp

/-- The guaranteed decay rate when every stay lasts at least `τ`. -/
noncomputable def rate (K τ : ℝ) : ℝ := 1 - stretch K τ / τ

/-- The rate is positive exactly when `sinh τ` exceeds `K τ / 2`. -/
theorem rate_pos {K τ : ℝ} (hτ : 0 < τ) : 0 < rate K τ ↔ K * τ / 2 < sinh τ := by
  rw [rate, sub_pos, div_lt_one hτ, stretch, ← arsinh_lt_arsinh (y := sinh τ), arsinh_sinh]

theorem rate_nonneg {K τ : ℝ} (hτ : 0 < τ) : 0 ≤ rate K τ ↔ K * τ / 2 ≤ sinh τ := by
  rw [rate, sub_nonneg, div_le_one hτ, stretch, ← arsinh_le_arsinh (y := sinh τ), arsinh_sinh]

end Switching
