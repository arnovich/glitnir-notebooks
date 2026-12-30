import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar estimates for the error and the integral of the dissipative norm.
The differential or Fourier analysis giving the input estimate remains external. -/

namespace PeriodicFlow

open Set

/-- Integrated balance prior to absorbing the mixed term, at unit viscosity. -/
def IntegratedControl (L R x T : ℝ) (q y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T,
    q t + (∫ s in (0 : ℝ)..t, (1 - q s / 2) * y s) ≤
      x + 5 * R / 14 + ∫ s in (0 : ℝ)..t, (L * Real.exp (-s)) * Real.sqrt (q s * y s)

/-- Young's inequality spends half the dissipative norm to remove the square root. -/
theorem mixed_term (L s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (L * Real.exp (-s)) * Real.sqrt (a * b) ≤
      b / 2 + (L ^ 2 / 2) * Real.exp (-2 * s) * a := by
  have he : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [Real.sqrt_mul ha, he]
  have h := sq_nonneg (L * Real.exp (-s) * Real.sqrt a - Real.sqrt b)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
  linarith only [h]

/-- Integrating the heat coefficient costs at most L²/4, uniformly in time. -/
private theorem heat_bound (L : ℝ) {M t : ℝ} (hM : 0 ≤ M) :
    (∫ s in (0 : ℝ)..t, (L ^ 2 / 2) * Real.exp (-2 * s) * M) ≤ L ^ 2 / 4 * M := by
  let f := fun s : ℝ => (L ^ 2 / 4 * M) * (1 - Real.exp (-2 * s))
  have hd (s : ℝ) : HasDerivAt f ((L ^ 2 / 2) * Real.exp (-2 * s) * M) s := by
    unfold f
    convert (((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp.const_sub 1).const_mul
      (L ^ 2 / 4 * M) using 1
    ring
  have hc : Continuous (fun s : ℝ => (L ^ 2 / 2) * Real.exp (-2 * s) * M) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t), show f 0 = 0 by simp [f], sub_zero]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

section

variable {L R x T : ℝ} {q y : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hq0 : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ q s) (hy0 : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ y s)
    (h : IntegratedControl L R x T q y)

include hq hy hq0 hy0 h

/-- Absorb the mixed term, retaining the remaining dissipative integral. -/
theorem dissipation (t : ℝ) (ht : t ∈ Icc 0 T) :
    q t + (∫ s in (0 : ℝ)..t, ((1 - q s) / 2) * y s) ≤
      x + 5 * R / 14 + ∫ s in (0 : ℝ)..t, (L ^ 2 / 2) * Real.exp (-2 * s) * q s := by
  let d := fun s => ((1 - q s) / 2) * y s
  let c := fun s => (L * Real.exp (-s)) * Real.sqrt (q s * y s)
  let b := fun s => (1 - q s / 2) * y s
  let k := fun s => (L ^ 2 / 2) * Real.exp (-2 * s) * q s
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have hd : ContinuousOn d (Icc 0 T) := by unfold d; fun_prop
  have hc : ContinuousOn c (Icc 0 T) := by unfold c; fun_prop
  have hb : ContinuousOn b (Icc 0 T) := by unfold b; fun_prop
  have hk : ContinuousOn k (Icc 0 T) := by unfold k; fun_prop
  have cmp : (∫ s in (0 : ℝ)..t, d s + c s) ≤ ∫ s in (0 : ℝ)..t, b s + k s := by
    apply intervalIntegral.integral_mono_on ht.1
      (((hd.add hc).mono sub).intervalIntegrable_of_Icc ht.1)
      (((hb.add hk).mono sub).intervalIntegrable_of_Icc ht.1)
    intro s hs
    change d s + c s ≤ b s + k s
    unfold d c b k
    linarith only [mixed_term L s (hq0 s (sub hs)) (hy0 s (sub hs))]
  rw [intervalIntegral.integral_add ((hd.mono sub).intervalIntegrable_of_Icc ht.1)
      ((hc.mono sub).intervalIntegrable_of_Icc ht.1),
    intervalIntegral.integral_add ((hb.mono sub).intervalIntegrable_of_Icc ht.1)
      ((hk.mono sub).intervalIntegrable_of_Icc ht.1)] at cmp
  unfold d c b k at cmp
  linarith only [cmp, h t ht]

/-- On a prefix below the barrier the remaining integral is nonnegative. -/
theorem dissipation_step (t : ℝ) (ht : t ∈ Icc 0 T)
    (guard : ∀ s ∈ Icc (0 : ℝ) t, q s ≤ 1) :
    q t ≤ x + 5 * R / 14 + ∫ s in (0 : ℝ)..t, (L ^ 2 / 2) * Real.exp (-2 * s) * q s := by
  refine le_trans (le_add_of_nonneg_right ?_) (dissipation hq hy hq0 hy0 h t ht)
  apply intervalIntegral.integral_nonneg ht.1
  intro s hs
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (guard s hs)) (by norm_num))
    (hy0 s ⟨hs.1, hs.2.trans ht.2⟩)

/-- A strict uniform gap converts the weighted integral to a time-independent bound. -/
theorem dissipation_bound {M : ℝ} (hM : M < 1) (bound : ∀ s ∈ Icc (0 : ℝ) T, q s ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, y s) ≤ (x + 5 * R / 14 + L ^ 2 / 4 * M) / ((1 - M) / 2) := by
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have left : ((1 - M) / 2) * (∫ s in (0 : ℝ)..t, y s) ≤
      ∫ s in (0 : ℝ)..t, ((1 - q s) / 2) * y s := by
    rw [← intervalIntegral.integral_const_mul]
    have hc : ContinuousOn (fun s => ((1 - q s) / 2) * y s) (Icc 0 T) := by fun_prop
    apply intervalIntegral.integral_mono_on ht.1
      (((hy.mono sub).const_mul _).intervalIntegrable_of_Icc ht.1)
      ((hc.mono sub).intervalIntegrable_of_Icc ht.1)
    intro s hs
    exact mul_le_mul_of_nonneg_right (by linarith [bound s (sub hs)]) (hy0 s (sub hs))
  have right : (∫ s in (0 : ℝ)..t, (L ^ 2 / 2) * Real.exp (-2 * s) * q s) ≤
      L ^ 2 / 4 * M := by
    have hc : ContinuousOn (fun s => (L ^ 2 / 2) * Real.exp (-2 * s) * q s) (Icc 0 T) :=
      by fun_prop
    have hd : Continuous (fun s : ℝ => (L ^ 2 / 2) * Real.exp (-2 * s) * M) := by fun_prop
    refine le_trans ?_ (heat_bound L (t := t) ((hq0 t ht).trans (bound t ht)))
    apply intervalIntegral.integral_mono_on ht.1 ((hc.mono sub).intervalIntegrable_of_Icc ht.1)
      (hd.intervalIntegrable 0 t)
    intro s hs
    exact mul_le_mul_of_nonneg_left (bound s (sub hs)) (by positivity)
  apply (le_div_iff₀ (half_pos (sub_pos.mpr hM))).mpr
  rw [mul_comm]
  linarith only [left, right, hq0 t ht, dissipation hq hy hq0 hy0 h t ht]

end

/-! With zero error and constant unit dissipation, there is no mixed term. -/
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ _s in (0 : ℝ)..t, (1 : ℝ)) ≤ 2 := by
  have h : IntegratedControl 0 0 1 1 (fun _ => 0) (fun _ => 1) := by
    intro s hs
    simpa using hs.2
  have bound := dissipation_bound (by fun_prop) (by fun_prop)
    (fun _ _ => le_rfl) (fun _ _ => zero_le_one) h (M := 0)
    zero_lt_one (fun _ _ => le_rfl) t ht
  norm_num at bound ⊢
  exact bound

end PeriodicFlow
