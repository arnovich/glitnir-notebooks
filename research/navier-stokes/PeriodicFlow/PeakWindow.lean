import PeriodicFlow.PeakCost

/-! Stop at the first contact with the upper level, then take the last
contact with the lower level before it. This keeps the earlier prefix
strictly below the upper level, even for paths with repeated crossings. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem peak_level {q : ℝ → ℝ} {a h : ℝ} (ha : 0 ≤ a)
    (cont : ContinuousOn q (Icc 0 a)) (start : q 0 ≤ h) (reach : h ≤ q a) :
    IsCompact (Icc (0:ℝ) a ∩ q ⁻¹' {h}) ∧ (Icc (0:ℝ) a ∩ q ⁻¹' {h}).Nonempty := by
  obtain ⟨r, mem, eq⟩ := intermediate_value_Icc ha cont ⟨start, reach⟩
  exact ⟨isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left,
    r, mem, eq⟩

private theorem peak_first {q : ℝ → ℝ} {a H : ℝ} (ha : 0 ≤ a)
    (cont : ContinuousOn q (Icc 0 a)) (start : q 0 ≤ H) (reach : H ≤ q a) :
    ∃ t ∈ Icc (0:ℝ) a, q t = H ∧ ∀ r ∈ Icc (0:ℝ) t, r < t → q r < H := by
  obtain ⟨compact, ne⟩ := peak_level ha cont start reach
  obtain ⟨t, first⟩ := compact.exists_isLeast ne
  refine ⟨t, first.1.1, first.1.2, ?_⟩
  intro r hr lt
  by_contra! high
  have ra := hr.2.trans first.1.1.2
  obtain ⟨v, mem, eq⟩ := intermediate_value_Icc hr.1
    (cont.mono (Icc_subset_Icc le_rfl ra)) ⟨start, high⟩
  exact lt.not_ge ((first.2 ⟨⟨mem.1, mem.2.trans ra⟩, eq⟩).trans mem.2)

private theorem peak_last {q : ℝ → ℝ} {t L : ℝ} (ht : 0 ≤ t)
    (cont : ContinuousOn q (Icc 0 t)) (start : q 0 ≤ L) (reach : L ≤ q t) :
    ∃ s ∈ Icc (0:ℝ) t, q s = L ∧ ∀ r ∈ Icc s t, L ≤ q r := by
  obtain ⟨compact, ne⟩ := peak_level ht cont start reach
  obtain ⟨s, last⟩ := compact.exists_isGreatest ne
  refine ⟨s, last.1.1, last.1.2, ?_⟩
  intro r hr
  by_contra! low
  have pos := last.1.1.1.trans hr.1
  obtain ⟨v, mem, eq⟩ := intermediate_value_Icc hr.2
    (cont.mono (Icc_subset_Icc pos le_rfl)) ⟨low.le, reach⟩
  have rs := mem.1.trans (last.2 ⟨⟨pos.trans mem.1, mem.2⟩, eq⟩)
  exact low.ne ((congrArg q (le_antisymm rs hr.1)).trans last.1.2)

/-- If reaching budget B entails an earlier excursion above H, extract
a crossing from L to H and bound the budget spent on this interval. -/
theorem peak_window {Z : Spectrum} {u f : ℝ → Spectrum} {N T L H B : ℝ}
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N) (ht : 0 ≤ T)
    (start : mass Z < L) (lo : L < H) (reach : B < logBudget u T)
    (hit : ∀ t ∈ Icc (0:ℝ) T, logBudget u t = B → ¬ ∀ s ∈ Icc (0:ℝ) t, logSize u s ≤ H)
    (pos : 0 < B) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ logBudget u t ≤ B ∧
      (∀ r ∈ Icc (0:ℝ) t, logSize u r ≤ H) ∧ (∀ r ∈ Icc s t, L ≤ logSize u r) ∧
      (∀ r ∈ Icc (0:ℝ) t, r < t → logSize u r < H) ∧
      4 * Real.log (H/L) ≤ logBudget u t - logBudget u s := by
  have cont : ContinuousOn (logSize u) (Icc 0 T) := cut.path.vel.total
  have prim : ContinuousOn (logBudget u) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      ((cont.pow 2).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rw [uIcc_of_le ht] at h
    exact h
  obtain ⟨b, hb, eq⟩ := intermediate_value_Icc ht prim
    (show B ∈ Icc (logBudget u 0) (logBudget u T) from
      ⟨by simpa [logBudget] using pos.le, reach.le⟩)
  have excess := hit b hb eq
  push Not at excess
  obtain ⟨a, ha, high⟩ := excess
  have aT := ha.2.trans hb.2
  have init : logSize u 0 < L := by
    refine lt_of_le_of_lt ?_ start
    simpa [logBudget] using peak_mass (cut.shorten ht) data hn le_rfl
  obtain ⟨t, mem, hH, early⟩ := peak_first ha.1
    (cont.mono (Icc_subset_Icc le_rfl aT)) (init.trans lo).le high.le
  have tT := mem.2.trans aT
  obtain ⟨s, hs, hL, floor⟩ := peak_last mem.1
    (cont.mono (Icc_subset_Icc le_rfl tT)) init.le (lo.le.trans_eq hH.symm)
  have cap : logBudget u t ≤ logBudget u b :=
    intervalIntegral.integral_mono_interval le_rfl mem.1 (mem.2.trans ha.2)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (((cont.pow 2).mono (Icc_subset_Icc le_rfl hb.2)).intervalIntegrable_of_Icc hb.1)
  refine ⟨s, t, hs.1, hs.2, tT, cap.trans_eq eq, ?_, floor, early,
    peak_cost cut hn hs.1 hs.2 tT hL hH ((mass_nonneg _).trans_lt start)⟩
  intro r hr
  rcases hr.2.eq_or_lt with same | prior
  · exact ((congrArg (logSize u) same).trans hH).le
  exact (early r hr prior).le

end PeriodicFlow
