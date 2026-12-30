import PeriodicFlow.CoarseReject
import PeriodicFlow.CoarseAccept
import PeriodicFlow.TruncationTheorem

/-! The minimum accepted order, allowing all finite subdivisions, is
asymptotic to exp(2a)/(48 a^5). The same limit holds at every error
between zero and half the analytic radius. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

theorem coarse_uniform_law (x : ℝ → ℝ)
    (hx : ∀ᶠ a : ℝ in atTop, 0 ≤ x a ∧ x a ≤ coarseRadius a) :
    Tendsto (fun a => (minimumOrder (CoarseAt a (x a)) : ℝ) / coarseScale a)
      atTop (𝓝 1) := by
  refine minimum_order_law (P := fun a => CoarseAt a (x a)) coarse_scale_limit ?_ ?_
  · intro c hc hc'
    filter_upwards [coarse_reject c hc hc', hx] with a lower h
    exact fun r hr pass => lower r hr (coarse_weaken h.1 pass)
  intro c hc
  filter_upwards [coarse_accept_radius c hc, hx] with a upper h
  exact upper _ (Nat.le_ceil _) _ h.1 h.2

theorem coarse_law : Tendsto (fun a => (minimumOrder (CoarsePass a) : ℝ) / coarseScale a)
    atTop (𝓝 1) :=
  coarse_uniform_law (fun _ => 0) (Eventually.of_forall fun _ =>
    ⟨le_rfl, by unfold coarseRadius; positivity⟩)

theorem coarse_radius_law : Tendsto
    (fun a => (minimumOrder (CoarseAt a (coarseRadius a)) : ℝ) / coarseScale a)
    atTop (𝓝 1) :=
  coarse_uniform_law coarseRadius (Eventually.of_forall fun _ =>
    ⟨by unfold coarseRadius; positivity, le_rfl⟩)

theorem coarse_ceiling_law : Tendsto (fun a => (minimumOrder (CoarsePass a) : ℝ) /
    (orderCeiling a (1/a^2)/(2*a))) atTop (𝓝 1) := by
  have t := coarse_law.div coarse_ceiling_limit one_ne_zero
  rw [div_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hs := coarse_scale_pos ha
  simp only [Pi.div_apply, div_div_eq_mul_div]
  field_simp

/-- The selected order really passes and its certificate yields the full
regularity ball. The default value of minimumOrder is never used. -/
theorem coarse_minimum (a x : ℝ) (hx : 0 ≤ x) (small : x ≤ coarseRadius a) :
    CoarseAt a x (minimumOrder (CoarseAt a x)) ∧
    (∀ n, CoarseAt a x n → minimumOrder (CoarseAt a x) ≤ n) ∧
    RegularBall (ladderCenter a (1/a^2)) x := by
  have lt : x < exp (-orderCeiling a (1/a^2)) :=
    small.trans_lt (half_lt_self (exp_pos _))
  have exists_order : ∃ n, CoarseAt a x n := (ladder_eventual a (1/a^2) hx lt).exists
  obtain ⟨pass,least⟩ := minimumOrder_spec exists_order
  exact ⟨pass,least,ladder_root hx pass⟩

end PeriodicFlow
