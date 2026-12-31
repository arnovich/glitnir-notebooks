import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A finite-interval comparison for the scalar error. The integral inequality is
an input to the theorem. No assumption here identifies it with a PDE solution. -/

namespace PeriodicFlow

open Set

/-- Compare at a maximum of the error divided by its integrating factor.
Only the factor is differentiated. -/
private theorem integral_bound {L a t : ℝ} {q : ℝ → ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hq : ContinuousOn q (Icc 0 t))
    (hstep : ∀ s ∈ Icc (0 : ℝ) t,
      q s ≤ a + ∫ r in (0 : ℝ)..s, (L ^ 2 / 2) * Real.exp (-2 * r) * q r) :
    q t ≤ a * Real.exp (L ^ 2 / 4) := by
  let k := fun r : ℝ => (L ^ 2 / 2) * Real.exp (-2 * r)
  let f := fun r : ℝ => Real.exp ((L ^ 2 / 4) * (1 - Real.exp (-2 * r)))
  have hf : Continuous f := by unfold f; fun_prop
  have hp (r : ℝ) : 0 < f r := Real.exp_pos _
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (hq.div hf.continuousOn (fun r _ => (hp r).ne'))
  let m := q s / f s
  have heq : q s = m * f s := (div_mul_cancel₀ _ (hp s).ne').symm
  have hmaj (r : ℝ) (hr : r ∈ Icc 0 t) : q r ≤ m * f r :=
    (div_le_iff₀ (hp r)).mp (hmax hr)
  have hc : Continuous (fun r => k r * (m * f r)) := by unfold k; fun_prop
  have hderiv (r : ℝ) : HasDerivAt (fun z => m * f z) (k r * (m * f r)) r := by
    have d := ((((hasDerivAt_id' r).const_mul (-2 : ℝ)).exp.const_sub 1).const_mul
      (L ^ 2 / 4)).exp.const_mul m
    unfold k f
    convert d using 1
    ring
  have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) hs.2
  have hleft : ContinuousOn (fun r => k r * q r) (Icc 0 s) :=
    (show Continuous k by unfold k; fun_prop).continuousOn.mul (hq.mono hsub)
  have hint : (∫ r in (0 : ℝ)..s, k r * q r) ≤ m * f s - m * f 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hderiv r) (hc.intervalIntegrable 0 s)]
    apply intervalIntegral.integral_mono_on hs.1
      (hleft.intervalIntegrable_of_Icc hs.1) (hc.intervalIntegrable 0 s)
    intro r hr
    exact mul_le_mul_of_nonneg_left (hmaj r (hsub hr))
      (mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hm : m ≤ a := by
    have h := (hstep s hs).trans (add_le_add_right hint a)
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0, mul_one] at h
    linarith
  have hft : f t ≤ Real.exp (L ^ 2 / 4) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)
  exact (hmaj t (right_mem_Icc.mpr ht)).trans
    ((mul_le_mul_of_nonneg_right hm (hp t).le).trans (mul_le_mul_of_nonneg_left hft ha))

/-- The guarded integral comparison improves its own premise uniformly.
At a first contact with one, comparison on the closed prefix gives a contradiction. -/
theorem barrier {L R x T : ℝ} {q : ℝ → ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hq : ContinuousOn q (Icc 0 T)) (h0 : q 0 ≤ x)
    (hstep : ∀ t ∈ Icc (0 : ℝ) T, (∀ s ∈ Icc (0 : ℝ) t, q s ≤ 1) →
      q t ≤ x + 5 * R / 14 + ∫ s in (0 : ℝ)..t, (L ^ 2 / 2) * Real.exp (-2 * s) * q s)
    (hsmall : (x + 5 * R / 14) * Real.exp (L ^ 2 / 4) < 1) :
    ∀ t ∈ Icc (0 : ℝ) T, q t ≤ (x + 5 * R / 14) * Real.exp (L ^ 2 / 4) ∧ q t < 1 := by
  have ha : 0 ≤ x + 5 * R / 14 := by positivity
  have prefixBound (t : ℝ) (ht : t ∈ Icc 0 T) (guard : ∀ s ∈ Icc (0 : ℝ) t, q s ≤ 1) :
      q t ≤ (x + 5 * R / 14) * Real.exp (L ^ 2 / 4) := by
    have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
    exact integral_bound ha ht.1 (hq.mono sub) (fun s hs =>
      hstep s (sub hs) (fun r hr => guard r ⟨hr.1, hr.2.trans hs.2⟩))
  have start : q 0 ≤ 1 := calc
    q 0 ≤ x := h0
    _ ≤ x + 5 * R / 14 := le_add_of_nonneg_right (by positivity)
    _ ≤ (x + 5 * R / 14) * Real.exp (L ^ 2 / 4) :=
      le_mul_of_one_le_right ha (Real.one_le_exp_iff.mpr (by positivity))
    _ ≤ 1 := hsmall.le
  have reach (r : ℝ) (hr : r ∈ Icc 0 T) (h : 1 ≤ q r) :
      ∃ s ∈ Icc (0 : ℝ) r, q s = 1 :=
    intermediate_value_Icc hr.1 (hq.mono (Icc_subset_Icc le_rfl hr.2)) ⟨start, h⟩
  have safe (r : ℝ) (hr : r ∈ Icc 0 T) : q r < 1 := by
    by_contra! h
    obtain ⟨s, hs, he⟩ := reach r hr h
    have compact : IsCompact (Icc (0 : ℝ) T ∩ q ⁻¹' {1}) :=
      isCompact_Icc.of_isClosed_subset
        (hq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨u, hu⟩ := compact.exists_isLeast ⟨s, ⟨hs.1, hs.2.trans hr.2⟩, he⟩
    have hit : q u = 1 := hu.1.2
    have guard : ∀ z ∈ Icc (0 : ℝ) u, q z ≤ 1 := by
      intro z hz
      have hzT : z ≤ T := hz.2.trans hu.1.1.2
      by_contra! hzq
      obtain ⟨y, hy, hey⟩ := reach z ⟨hz.1, hzT⟩ hzq.le
      have huy : u ≤ y := hu.2 ⟨⟨hy.1, hy.2.trans hzT⟩, hey⟩
      exact hzq.ne ((congrArg q (hz.2.antisymm (huy.trans hy.2))).trans hit).symm
    exact (prefixBound u hu.1.1 guard).trans_lt hsmall |>.ne hit
  intro t ht
  exact ⟨prefixBound t ht (fun s hs => (safe s ⟨hs.1, hs.2.trans ht.2⟩).le), safe t ht⟩

/-! The residual budget alone permits the whole line segment up to 1/2. -/
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t / 2 ≤ 1 / 2 ∧ t / 2 < 1 := by
  have h := barrier (q := fun s => s / 2) (T := 1) (L := 0) (R := 7 / 5) (x := 0)
    le_rfl (by norm_num) (by fun_prop) (by norm_num)
    (by
      intro s hs _
      norm_num
      linarith [hs.2])
    (by norm_num) t ht
  norm_num at h
  exact h

end PeriodicFlow
