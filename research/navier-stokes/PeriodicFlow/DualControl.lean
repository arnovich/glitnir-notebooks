import PeriodicFlow.DualBarrier

/-! A strict initial margin spends a finite dissipation budget, uniform
over the interval and the compatible functions. The comparison uses only
integrated bounds for the size and residual envelopes. -/

namespace PeriodicFlow
open Set MeasureTheory

variable {L H A B C x T seed costCap : ℝ} {F S q y h : ℝ → ℝ}

/-- Cap the nonlinear term by U on the current prefix. Young's inequality
leaves the fraction (1-U)/2 of dissipation on the left. -/
theorem envelope_balance (cf : Continuous F) (cs : Continuous S)
    (force : ∀ t ∈ Icc (0 : ℝ) T, x + (∫ s in (0 : ℝ)..t, F s) ≤ seed)
    (cq : ContinuousOn q (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (ch : ContinuousOn h (Icc 0 T)) (hq : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ q s)
    (hy : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ y s) (h0 : q 0 ≤ x)
    (step : ∀ t ∈ Icc (0 : ℝ) T, q t + (∫ s in (0 : ℝ)..t, y s) ≤
      q 0 + (∫ s in (0 : ℝ)..t, h s))
    (cost : ∀ s ∈ Icc (0 : ℝ) T, h s ≤ F s +
      S s * Real.sqrt (q s * y s) + q s / 2 * y s)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (U : ℝ)
    (guard : ∀ s ∈ Icc (0 : ℝ) t, q s ≤ U) :
    q t + (1 - U) / 2 * (∫ s in (0 : ℝ)..t, y s) ≤
      seed + ∫ s in (0 : ℝ)..t, S s ^ 2 / 2 * q s := by
  let k := fun s => S s ^ 2 / 2
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have ck : Continuous k := by unfold k; fun_prop
  have ia := cf.intervalIntegrable (μ := volume) 0 t
  have ib : IntervalIntegrable (fun s => k s * q s) volume 0 t :=
    ((ck.continuousOn.mul cq).mono sub).intervalIntegrable_of_Icc ht.1
  have iy := (cy.mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have ic := iy.const_mul ((1 + U) / 2)
  have cmp : (∫ s in (0 : ℝ)..t, h s) ≤
      ∫ s in (0 : ℝ)..t, F s + k s * q s + (1 + U) / 2 * y s := by
    refine intervalIntegral.integral_mono_on ht.1
      ((ch.mono sub).intervalIntegrable_of_Icc ht.1) ((ia.add ib).add ic) ?_
    intro s hs
    have nonneg := hy s (sub hs)
    have young : S s * Real.sqrt (q s * y s) ≤ y s / 2 + k s * q s := by
      simpa only [k, neg_zero, mul_zero, Real.exp_zero, mul_one] using
        mixed_term (S s) 0 (hq s (sub hs)) nonneg
    linarith only [cost s (sub hs), young, mul_le_mul_of_nonneg_right (guard s hs) nonneg]
  rw [intervalIntegral.integral_add (ia.add ib) ic, intervalIntegral.integral_add ia ib,
    intervalIntegral.integral_const_mul] at cmp
  change _ ≤ seed + ∫ s in (0 : ℝ)..t, k s * q s
  linarith only [step t ht, h0, cmp, force t ht]

/-- A comparison valid for any continuous forcing and size envelopes with
uniform integral bounds. The size contributes half the integral of its square. -/
theorem envelope_control (cf : Continuous F) (cs : Continuous S) (hx : 0 ≤ x)
    (force : ∀ t, x + (∫ s in (0 : ℝ)..t, F s) ≤ seed)
    (budget : ∀ t, (∫ s in (0 : ℝ)..t, S s ^ 2 / 2) ≤ costCap)
    (ok : seed * Real.exp costCap < 1) :
    ∃ D : ℝ, ∀ (T : ℝ) (q y h : ℝ → ℝ),
      ContinuousOn q (Icc 0 T) → ContinuousOn y (Icc 0 T) → ContinuousOn h (Icc 0 T) →
      (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ q s) → (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ y s) → q 0 ≤ x →
      (∀ t ∈ Icc (0 : ℝ) T, q t + (∫ s in (0 : ℝ)..t, y s) ≤ q 0 + (∫ s in (0 : ℝ)..t, h s)) →
      (∀ s ∈ Icc (0 : ℝ) T, h s ≤ F s +
        S s * Real.sqrt (q s * y s) + q s / 2 * y s) →
      ∀ t ∈ Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..t, y s) ≤ D := by
  let M := seed * Real.exp costCap
  let k := fun s => S s ^ 2 / 2
  have ck : Continuous k := by unfold k; fun_prop
  have hk (s : ℝ) : 0 ≤ k s := div_nonneg (sq_nonneg _) (by norm_num)
  have start : x ≤ seed := by simpa using force 0
  have cost0 : 0 ≤ costCap := by simpa using budget 0
  refine ⟨(seed + costCap) / ((1 - M) / 2), ?_⟩
  intro T q y h cq cy ch hq hy h0 step cost t ht
  have balance := envelope_balance cf cs (fun t _ => force t) cq cy ch hq hy h0 step cost
  have bound : ∀ s ∈ Icc (0 : ℝ) T, q s ≤ M := by
    apply dual_barrier (hx.trans start) cost0 cq ck hk budget (h0.trans start) ok
    intro s hs guard
    simpa only [sub_self, zero_div, zero_mul, add_zero, k] using balance s hs 1 guard
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have left := balance t ht M (fun s hs => bound s (sub hs))
  have cmp : (∫ s in (0 : ℝ)..t, k s * q s) ≤ costCap := by
    refine le_trans ?_ (budget t)
    refine intervalIntegral.integral_mono_on ht.1
      (((ck.continuousOn.mul cq).mono sub).intervalIntegrable_of_Icc ht.1)
      (ck.intervalIntegrable 0 t) ?_
    exact fun s hs => mul_le_of_le_one_right (hk s) ((bound s (sub hs)).trans ok.le)
  apply (le_div_iff₀ (half_pos (sub_pos.mpr ok))).mpr
  rw [mul_comm]
  exact ((le_add_of_nonneg_left (hq t ht)).trans left).trans (add_le_add le_rfl cmp)

theorem dual_control (hl : 0 ≤ L) (hh : 0 ≤ H) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hx : 0 ≤ x)
    (ok : dualSeed x A B C * Real.exp (dualCost L H) < 1) :
    ∃ D : ℝ, ∀ (T : ℝ) (q y h : ℝ → ℝ),
      ContinuousOn q (Icc 0 T) → ContinuousOn y (Icc 0 T) → ContinuousOn h (Icc 0 T) →
      (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ q s) → (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ y s) → q 0 ≤ x →
      (∀ t ∈ Icc (0 : ℝ) T, q t + (∫ s in (0 : ℝ)..t, y s) ≤ q 0 + (∫ s in (0 : ℝ)..t, h s)) →
      (∀ s ∈ Icc (0 : ℝ) T, h s ≤ dualForce A B C s +
        dualSize L H s * Real.sqrt (q s * y s) + q s / 2 * y s) →
      ∀ t ∈ Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..t, y s) ≤ D := by
  refine envelope_control (by unfold dualForce; fun_prop) (by unfold dualSize; fun_prop)
    hx ?_ (dual_cost_bound hl hh) ok
  intro t
  unfold dualSeed
  linarith only [dual_force_bound ha hb hc t]

end PeriodicFlow
