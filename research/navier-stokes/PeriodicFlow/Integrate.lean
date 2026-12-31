import PeriodicFlow.Dissipation

/-! Integrate the heat residual and the normalized acceleration bound on each prefix. -/
namespace PeriodicFlow
open Set

theorem heat_integral {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 < d) :
    (∫ s in (0 : ℝ)..t, b * Real.exp (-d * s)) ≤ b / d := by
  let f := fun s : ℝ => b / d * (1 - Real.exp (-d * s))
  have deriv (s : ℝ) : HasDerivAt f (b * Real.exp (-d * s)) s := by
    unfold f
    convert (((hasDerivAt_id' s).const_mul (-d)).exp.const_sub 1).const_mul (b / d) using 1
    field_simp
  have hc : Continuous (fun s : ℝ => b * Real.exp (-d * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s)
    (hc.intervalIntegrable 0 t), show f 0 = 0 by simp [f], sub_zero]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

theorem integrate_forcing {L R x T : ℝ} {q y h : ℝ → ℝ} (hR : 0 ≤ R)
    (cq : ContinuousOn q (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (ch : ContinuousOn h (Icc 0 T)) (hx : q 0 ≤ x)
    (step : ∀ t ∈ Icc (0 : ℝ) T, q t + (∫ s in (0 : ℝ)..t, y s) ≤
      q 0 + (∫ s in (0 : ℝ)..t, h s))
    (cost : ∀ s ∈ Icc (0 : ℝ) T, h s ≤
      (5 * R / 7) * Real.exp (-2 * s) + (L * Real.exp (-s)) * Real.sqrt (q s * y s) +
        q s / 2 * y s) : IntegratedControl L R x T q y := by
  intro t ht
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  let a := fun s : ℝ => 5 * R / 7 * Real.exp (-2 * s)
  let b := fun s : ℝ => (L * Real.exp (-s)) * Real.sqrt (q s * y s)
  let c := fun s : ℝ => q s / 2 * y s
  have ca : ContinuousOn a (Icc 0 T) := by unfold a; fun_prop
  have cb : ContinuousOn b (Icc 0 T) := by unfold b; fun_prop
  have cc : ContinuousOn c (Icc 0 T) := by unfold c; fun_prop
  have ia := (ca.mono sub).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1
  have ib := (cb.mono sub).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1
  have ic := (cc.mono sub).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1
  have iy := (cy.mono sub).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1
  have cmp : (∫ s in (0 : ℝ)..t, h s) ≤ ∫ s in (0 : ℝ)..t, a s + b s + c s :=
    intervalIntegral.integral_mono_on ht.1 ((ch.mono sub).intervalIntegrable_of_Icc ht.1)
      ((ia.add ib).add ic) (fun s hs => cost s (sub hs))
  rw [intervalIntegral.integral_add (ia.add ib) ic, intervalIntegral.integral_add ia ib] at cmp
  have eq : (fun s => (1 - q s / 2) * y s) = fun s => y s - c s := by
    funext s
    unfold c
    ring
  rw [eq, intervalIntegral.integral_sub iy ic]
  have budget : (∫ s in (0 : ℝ)..t, a s) ≤ (5 * R / 7) / 2 :=
    heat_integral (by positivity) (by norm_num)
  change q t + _ ≤ x + 5 * R / 14 + ∫ s in (0 : ℝ)..t, b s
  linarith only [step t ht, hx, cmp, budget]

end PeriodicFlow
