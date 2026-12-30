import PeriodicFlow.LadderMixed
import PeriodicFlow.OrderCubicMiss

/-! A rational test at the lower corner propagates to all larger center
masses. The obstruction uses the specified cubic majorants. -/
namespace PeriodicFlow

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem ladder_guard {m : ℝ} (big : 15/2 ≤ m) :
    CubicGuard m (1/3) (3/32) (455247/500000) ∧ 33/16 ≤ m*(455247/500000) := by
  have base : CubicGuard (15/2) (1/3) (3/32) (455247/500000) := by norm_num [CubicGuard]
  exact ⟨base.mono_m (by norm_num) (by norm_num) big, by linarith only [big]⟩

theorem ladder_all_cubic {a b : ℝ} (big : 15/2 ≤ |a|+|b|) (low : 1/2 ≤ |a|^2*|b|)
    (high : |a|^2*|b| ≤ 1) : AllCubic (ladderCenter a b) (ladderResponse a b) (|a|+|b|) |a*b| := by
  intro T P p l d e sp hp he hl hd
  obtain ⟨test,edge⟩ := ladder_guard big
  obtain ⟨lower,upper⟩ := ladder_mixed low high
  obtain ⟨support,sb⟩ := ladder_support a b
  have sa : ∀ k ∉ sumSupport ladderAxes, ladderCenter a b k = 0 := fun k hk =>
    support k (fun h => hk (Finset.mem_union.mpr (Or.inl h)))
  have split := cubic_triangle sa sb sp (ladder_shells a b)
  have hm := (mass_nonneg _).trans (ladder_mass a b).le
  have hn := (mass_nonneg _).trans (ladder_size a b).le
  have floor := lower.trans (split.trans (add_le_add hl hd))
  have pos := (mass_nonneg _).trans hl
  have nonneg := (mass_nonneg _).trans hd
  have hf : (0:ℝ) ≤ 1/3 := by norm_num
  refine ⟨cubic_miss hm hn hp pos nonneg he hf floor test, ?_⟩
  intro t r path
  obtain ⟨ht,paid,cases⟩ := cubic_restart hm hn hp pos nonneg he hf floor test edge path
  obtain ⟨la,lb⟩ := ladder_laps a b
  exact cubic_endpoint sa sb sp la lb (ladder_mass a b) upper hl ht paid cases

end PeriodicFlow
