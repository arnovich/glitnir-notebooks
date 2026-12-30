import MissingBit.Model

/-!
# Picard iteration for integrable rates

On the observation interval, assume a uniform Lipschitz bound in the state and
integrability along each continuous path. Integrating once for each iteration
gives a factorial denominator. Some iterate therefore contracts in the ordinary
supremum metric, even when the first step expands distances.
-/

open MeasureTheory Set
open scoped NNReal

namespace MissingBit
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

private abbrev Curve (E : Type*) [TopologicalSpace E] := C(horizon, E)

private theorem ordered : (0 : ℝ) ≤ 25 := by norm_num

/-- Extend a curve constantly beyond the two endpoints. -/
private def extendCurve (x : Curve E) : ℝ → E := IccExtend ordered x

private theorem extend_cont (x : Curve E) : Continuous (extendCurve x) :=
  x.continuous.Icc_extend'

private theorem extend_mem (x : Curve E) {t : ℝ} (ht : t ∈ horizon) :
    extendCurve x t = x ⟨t, ht⟩ :=
  IccExtend_of_mem ordered x ht

section Operator

variable (F : ℝ → E → E)
  (hint : ∀ x : ℝ → E, ContinuousOn x horizon →
    IntervalIntegrable (fun t => F t (x t)) volume 0 25)
  (x₀ : E)

include hint in
private theorem integrable_prefix (x : Curve E) (t : horizon) :
    IntervalIntegrable (fun s => F s (extendCurve x s)) volume 0 t.val := by
  apply (hint _ (extend_cont x).continuousOn).mono_set
  rw [uIcc_of_le ordered]
  exact uIcc_subset_Icc (left_mem_Icc.mpr ordered) t.property

variable [NormedSpace ℝ E]

/-- One integral step defines a continuous curve even for a discontinuous field. -/
private def step (x : Curve E) : Curve E where
  toFun t := x₀ + ∫ s in (0 : ℝ)..t.val, F s (extendCurve x s)
  continuous_toFun := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hint _ (extend_cont x).continuousOn) left_mem_uIcc
    rw [uIcc_of_le ordered] at hc
    exact (continuousOn_const.add hc).domRestrict

private theorem step_apply (x : Curve E) (t : horizon) :
    step F hint x₀ x t = x₀ + ∫ s in (0 : ℝ)..t.val, F s (extendCurve x s) := rfl

/-- Integrating the pointwise error gains one power of time and one factorial factor. -/
private theorem integrate_power (L t d : ℝ) (n : ℕ) :
    (∫ s in (0 : ℝ)..t, L ^ (n + 1) * s ^ n / n.factorial * d) =
      (L * t) ^ (n + 1) / (n + 1).factorial * d := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, ← mul_div_assoc, div_div]

variable {L : ℝ≥0} (hlip : ∀ t ∈ horizon, LipschitzWith L (F t))

include hlip in
/-- After n steps the initial supremum distance is scaled by at most (L t)^n / n!. -/
private theorem iterate_error (x y : Curve E) (n : ℕ) (t : horizon) :
    dist ((step F hint x₀)^[n] x t) ((step F hint x₀)^[n] y t) ≤
      ((L : ℝ) * t.val) ^ n / n.factorial * dist x y := by
  induction n generalizing t with
  | zero =>
    simpa using ContinuousMap.dist_apply_le_dist (f := x) (g := y) t
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_apply, step_apply,
      dist_eq_norm, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (integrable_prefix F hint _ t) (integrable_prefix F hint _ t),
      ← integrate_power]
    apply intervalIntegral.norm_integral_le_of_norm_le t.property.1
    · refine Filter.Eventually.of_forall fun s hs => ?_
      have hs' : s ∈ horizon := ⟨hs.1.le, hs.2.trans t.property.2⟩
      rw [← dist_eq_norm, extend_mem _ hs', extend_mem _ hs']
      refine ((hlip s hs').dist_le_mul _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih ⟨s, hs'⟩) L.coe_nonneg).trans_eq ?_
      rw [mul_pow, pow_succ (L : ℝ)]
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

include hlip in
/-- The factor (25 L)^n / n! eventually falls below one. -/
private theorem contracting_iterate :
    ∃ (n : ℕ) (k : ℝ≥0), ContractingWith k (step F hint x₀)^[n] := by
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop ((L : ℝ) * 25)
    |>.eventually (gt_mem_nhds zero_lt_one)).exists
  have hn0 : 0 ≤ ((L : ℝ) * 25) ^ n / n.factorial := by positivity
  refine ⟨n, ⟨_, hn0⟩, hn, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  apply (ContinuousMap.dist_le (mul_nonneg hn0 dist_nonneg)).mpr
  intro t
  refine (iterate_error F hint x₀ hlip x y n t).trans ?_
  have h0 := t.property.1
  have h25 := t.property.2
  gcongr

/-- Values of a solution outside the interval play no role in the integral. -/
private theorem solution_fixed {x : ℝ → E} (hx : IntegralSolution F x₀ x) :
    Function.IsFixedPt (step F hint x₀) (⟨_, hx.cont.domRestrict⟩ : Curve E) := by
  let c : Curve E := ⟨_, hx.cont.domRestrict⟩
  change step F hint x₀ c = c
  apply ContinuousMap.ext
  intro t
  rw [step_apply]
  change _ = x t
  rw [hx.eqn t t.property]
  apply congrArg (x₀ + ·)
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ horizon := uIcc_subset_Icc (left_mem_Icc.mpr ordered) t.property hs
  exact congrArg (F s) (extend_mem c hs')

end Operator

variable [NormedSpace ℝ E] [CompleteSpace E] (F : ℝ → E → E)
  (hL : ∃ L : ℝ≥0, ∀ t ∈ horizon, LipschitzWith L (F t))
  (hint : ∀ x : ℝ → E, ContinuousOn x horizon →
    IntervalIntegrable (fun t => F t (x t)) volume 0 25)

include hL hint in
/-- Each starting value admits a continuous solution of the integral equation. -/
theorem integral_exists (x₀ : E) : ∃ x : ℝ → E, IntegralSolution F x₀ x := by
  obtain ⟨L, hlip⟩ := hL
  obtain ⟨n, k, hk⟩ := contracting_iterate F hint x₀ hlip
  let c := ContractingWith.fixedPoint (step F hint x₀)^[n] hk
  have hc : step F hint x₀ c = c := hk.isFixedPt_fixedPoint_iterate
  refine ⟨extendCurve c, (extend_cont c).continuousOn, hint _ (extend_cont c).continuousOn, ?_⟩
  intro t ht
  rw [extend_mem c ht]
  exact (congrArg (fun y : Curve E => y ⟨t, ht⟩) hc).symm

include hL hint in
/-- Any two solutions with the same initial value agree throughout the interval. -/
theorem integral_unique {x₀ : E} {x y : ℝ → E} (hx : IntegralSolution F x₀ x)
    (hy : IntegralSolution F x₀ y) : EqOn x y horizon := by
  obtain ⟨L, hlip⟩ := hL
  obtain ⟨n, k, hk⟩ := contracting_iterate F hint x₀ hlip
  have heq := hk.fixedPoint_unique ((solution_fixed F hint x₀ hx).iterate n)
  have heq' := hk.fixedPoint_unique ((solution_fixed F hint x₀ hy).iterate n)
  intro t ht
  exact congrArg (fun c : Curve E => c ⟨t, ht⟩) (heq.trans heq'.symm)

end
end MissingBit
