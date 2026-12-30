import PeriodicFlow.OrderBudget
import PeriodicFlow.Continuation

/-! A rational schedule selects the cuts and radii at arbitrary finite order.
The decay enclosures may differ across adjacent intervals. Each one must
independently enclose the exact decay at its own endpoint. -/
noncomputable section
namespace PeriodicFlow
set_option maxRecDepth 8192

def LastGuard (m u A : ℝ) (r : ℕ) (a x top : ℝ) : Prop :=
  0 ≤ a ∧ top ≤ 1 ∧ 1 ≤ top * (1+a/256)^256 ∧
  SupportPass x (A * (orderLoss r (1-0) - orderLoss r (1-top)))
    (orderCost m u top - orderCost m u 0)

def StepGuard (m u A : ℝ) (r : ℕ) (a b x y top bot : ℝ) : Prop :=
  let C := orderCost m u top - orderCost m u bot
  let D := A * (orderLoss r (1-bot) - orderLoss r (1-top))
  0 ≤ a ∧ a < b ∧ b ≤ 256 ∧ top ≤ 1 ∧ 1 ≤ top * (1+a/256)^256 ∧
  0 ≤ bot ∧ bot ≤ (1-b/256)^256 ∧ C < 256 ∧
  x+D < y * (1-C/256)^256 ∧ 0 ≤ y ∧ y < 1

inductive Schedule (m u A : ℝ) (r : ℕ) : ℝ → ℝ → Prop where
  | last {a x top : ℝ} (guard : LastGuard m u A r a x top) : Schedule m u A r a x
  | step {a b x y top bot : ℝ} (rest : Schedule m u A r b y)
      (guard : StepGuard m u A r a b x y top bot) : Schedule m u A r a x

private theorem schedule_top {a top : ℝ} (ha : 0 ≤ a) (test : 1 ≤ top * (1+a/256)^256) :
    Real.exp (-a) ≤ top := by
  have pos : 0 ≤ top := nonneg_of_mul_nonneg_left (zero_le_one.trans test) (by positivity)
  have bound := support_exp_lower (c := a) 256 (by decide) (by positivity)
  norm_num only [Nat.cast_ofNat] at bound
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact test.trans (mul_le_mul_of_nonneg_left bound pos)

private theorem schedule_floor {c : ℝ} (hc : c ≤ 256) :
    (1-c/256)^256 ≤ Real.exp (-c) := by
  have bound := support_exp_lower (c := -c) 256 (by decide) (by norm_num; linarith only [hc])
  simpa only [Nat.cast_ofNat, neg_div, ← sub_eq_add_neg] using bound

theorem Schedule.chain {S : Finset RefGrid} {z g : ℝ → Spectrum} {m u A a x : ℝ} {r : ℕ}
    (sched : Schedule m u A r a x) (trial : FiniteTrial S z g)
    (hm : 0 ≤ m) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (size : ∀ t : ℝ, 0 ≤ t → mass (velocity frequency (z t)) ≤
      (m+u*(1-Real.exp (-t))) * Real.exp (-t))
    (defect : ∀ t : ℝ, 0 ≤ t → mass (residualDefect (z t) (g t)) ≤
      A * Real.exp (-t)^2 * (1-Real.exp (-t))^r) :
    TrialChain S z g a x := by
  induction sched with
  | last guard =>
    obtain ⟨ha, cap, upper, pass⟩ := guard
    have top := schedule_top ha upper
    exact .last
      (fun t ht => order_cost_budget trial hm hu size ha ht top cap le_rfl (Real.exp_pos _).le)
      (fun t ht => order_loss_budget trial hA defect ha ht top cap le_rfl (Real.exp_pos _).le)
      (guard_pass pass)
  | @step a b x y top bot _ guard ih =>
    obtain ⟨ha, hab, hb, cap, upper, pos, lower, cost, advance, hy, small⟩ := guard
    have left := schedule_top ha upper
    have right := lower.trans (schedule_floor hb)
    refine .step ih hab (order_cost_budget trial hm hu size ha hab.le left cap pos right)
      (order_loss_budget trial hA defect ha hab.le left cap pos right) ?_ small
    rw [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv y, ← Real.exp_neg]
    exact advance.le.trans (mul_le_mul_of_nonneg_left (schedule_floor cost.le) hy)

end PeriodicFlow
