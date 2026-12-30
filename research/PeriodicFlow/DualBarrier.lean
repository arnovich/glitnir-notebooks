import PeriodicFlow.Compare
import PeriodicFlow.DualBudget

/-! Integrated heat budgets and the first-contact argument for two shells.
The mixed product decays at rate 5, so its cost is exactly L H / 5. -/

namespace PeriodicFlow
open Set MeasureTheory

theorem dual_square (L H s : ℝ) :
    dualSize L H s ^ 2 / 2 = dualForce (L ^ 2 / 2) (L * H) (H ^ 2 / 2) s := by
  have sq1 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have cross : Real.exp (-5 * s) = Real.exp (-s) * Real.exp (-4 * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have sq4 : Real.exp (-8 * s) = Real.exp (-4 * s) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [dualSize, dualForce, sq1, cross, sq4]
  ring

theorem dual_force_bound {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, dualForce A B C s) ≤ A / 2 + B / 5 + C / 8 := by
  have ci (b d : ℝ) : Continuous (fun s : ℝ => b * Real.exp (-d * s)) := by fun_prop
  have i2 := (ci A 2).intervalIntegrable (μ := volume) 0 t
  have i5 := (ci B 5).intervalIntegrable (μ := volume) 0 t
  have i8 := (ci C 8).intervalIntegrable (μ := volume) 0 t
  unfold dualForce
  rw [intervalIntegral.integral_add (i2.add i5) i8, intervalIntegral.integral_add i2 i5]
  exact add_le_add (add_le_add (heat_integral ha (by norm_num)) (heat_integral hb (by norm_num)))
    (heat_integral hc (by norm_num))

theorem dual_cost_bound {L H : ℝ} (hl : 0 ≤ L) (hh : 0 ≤ H) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, dualSize L H s ^ 2 / 2) ≤ dualCost L H := by
  simp_rw [dual_square]
  refine (dual_force_bound (by positivity) (mul_nonneg hl hh) (by positivity) t).trans_eq ?_
  unfold dualCost
  ring

/-- Gronwall on a prefix below one improves the guard. Use its strict gap
at first contact to rule out contact on any interval. -/
theorem dual_barrier_on {a C T : ℝ} {q k : ℝ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hq : ContinuousOn q (Icc 0 T)) (hk : ContinuousOn k (Icc 0 T)) (hk0 : ∀ s, 0 ≤ k s)
    (budget : ∀ t ∈ Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..t, k s) ≤ C)
    (start : q 0 ≤ a) (ok : a * Real.exp C < 1)
    (step : ∀ t ∈ Icc (0 : ℝ) T, (∀ s ∈ Icc (0 : ℝ) t, q s ≤ 1) →
      q t ≤ a + ∫ s in (0 : ℝ)..t, k s * q s) :
    ∀ t ∈ Icc (0 : ℝ) T, q t ≤ a * Real.exp C := by
  have prefixBound (t : ℝ) (ht : t ∈ Icc 0 T) (guard : ∀ s ∈ Icc (0 : ℝ) t, q s ≤ 1) :
      q t ≤ a * Real.exp C := by
    have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
    exact integral_comparison_budget ha ht.1 (hq.mono sub) (hk.mono sub) (fun s _ => hk0 s)
      (fun s hs => step s (sub hs) (fun r hr => guard r ⟨hr.1, hr.2.trans hs.2⟩)) (budget t ht)
  have init : q 0 ≤ 1 := start.trans
    ((le_mul_of_one_le_right ha (Real.one_le_exp_iff.mpr hc)).trans ok.le)
  have reach (r : ℝ) (hr : r ∈ Icc 0 T) (h : 1 ≤ q r) :
      ∃ s ∈ Icc (0 : ℝ) r, q s = 1 :=
    intermediate_value_Icc hr.1 (hq.mono (Icc_subset_Icc le_rfl hr.2)) ⟨init, h⟩
  have below (r : ℝ) (hr : r ∈ Icc 0 T) : q r < 1 := by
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
    exact (prefixBound u hu.1.1 guard).trans_lt ok |>.ne hit
  intro t ht
  exact prefixBound t ht (fun s hs => (below s ⟨hs.1, hs.2.trans ht.2⟩).le)

/-- Specialization to globally continuous envelope functions. -/
theorem dual_barrier {a C T : ℝ} {q k : ℝ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hq : ContinuousOn q (Icc 0 T)) (hk : Continuous k) (hk0 : ∀ s, 0 ≤ k s)
    (budget : ∀ t, (∫ s in (0 : ℝ)..t, k s) ≤ C)
    (start : q 0 ≤ a) (ok : a * Real.exp C < 1)
    (step : ∀ t ∈ Icc (0 : ℝ) T, (∀ s ∈ Icc (0 : ℝ) t, q s ≤ 1) →
      q t ≤ a + ∫ s in (0 : ℝ)..t, k s * q s) :
    ∀ t ∈ Icc (0 : ℝ) T, q t ≤ a * Real.exp C := by
  exact dual_barrier_on ha hc hq hk.continuousOn hk0 (fun t _ => budget t) start ok step

end PeriodicFlow
