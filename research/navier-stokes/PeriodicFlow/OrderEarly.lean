import PeriodicFlow.DrivenPath
import PeriodicFlow.OrderBarrier

/-! A small instantaneous trial norm cannot rescue the two-term estimate.
At the first possible restart the scalar comparison has already accrued
more than two units of error, even ignoring the second mode's cost. -/
noncomputable section
namespace PeriodicFlow
set_option maxRecDepth 8192

def EarlyGuard (m l s u v : ℝ) : Prop :=
  0 < s ∧ s ≤ 256 ∧ 1 ≤ u * (1+s/256)^256 ∧
  0 ≤ v ∧ v ≤ (1-s/256)^256 ∧ 2 ≤ m*v ∧
  6 < l/9 * (1-(1+3*s)*u^3) * (1+(m^2/4*v^2)/256)^256

variable {m n l L s u v t r : ℝ}

private theorem first_cost (hm : 0 ≤ m) (hn : 0 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    drivenK m 0 a - drivenK m 0 b ≤ drivenK m n a - drivenK m n b := by
  let extra := fun t => tailLoss (m*n) 0 (n^2/2) t (Real.exp (-t))
  have eq (z : ℝ) : drivenK m n z = drivenK m 0 z + extra z := by
    unfold extra drivenK tailCost tailLoss
    ring
  have monotone : 0 ≤ extra a - extra b := by
    refine le_trans ?_ (cubic_loss_budget (mul_nonneg hm hn) le_rfl (by positivity)
      ha hab le_rfl (Real.exp_pos _).le le_rfl)
    apply intervalIntegral.integral_nonneg hab
    intro z hz
    have := ha.trans hz.1
    positivity
  rw [eq a, eq b]
  linarith only [monotone]

private theorem reduced_partition (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ L)
    (path : DrivenPartition m n L t r) : DrivenPartition m 0 L t r := by
  induction path with
  | start hx => exact .start hx
  | step prev hab cost loss advance ih =>
    have ha := (before_cut hm hn hl le_rfl prev).1
    exact .step ih hab ((first_cost hm hn ha hab).trans cost) loss advance

theorem driven_floor {S : Finset RefGrid} {A B : Spectrum}
    (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (la : supportLap A = A) (lb : supportLap B = (2:ℝ) • B) (t : ℝ) :
    mass A * Real.exp (-t) ≤ mass (drivenPath A B t) := by
  rw [mul_comm, ← mass_scale A (Real.exp_pos _).le]
  have off : ∀ k ∉ S, ‖(Real.exp (-t) • A) k‖ = 0 := by
    intro k hk
    simp [sa _ hk]
  have out : ∀ k ∉ S, ‖drivenPath A B t k‖ = 0 := by
    intro k hk
    simp [drivenPath, sa _ hk, sb _ hk]
  rw [mass, mass, tsum_eq_sum off, tsum_eq_sum out]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : A k = 0
  · simpa only [Pi.smul_apply, hk, smul_zero, norm_zero] using norm_nonneg (drivenPath A B t k)
  have f : (frequency k ^ 2 - 1) • A k = 0 := by
    rw [sub_smul, one_smul, show frequency k ^ 2 • A k = A k from congrFun la k, sub_self]
  have rate := sub_eq_zero.mp ((smul_eq_zero.mp f).resolve_right hk)
  have h : (frequency k ^ 2 - 2) • B k = 0 := by
    rw [sub_smul, show frequency k ^ 2 • B k = (2:ℝ) • B k from congrFun lb k, sub_self]
  have zero := (smul_eq_zero.mp h).resolve_left (by rw [rate]; norm_num)
  simp [drivenPath, zero]

private theorem exp_small {x : ℝ} (hx : x ≤ 1) : Real.exp x < 3 := by
  refine (Real.exp_le_exp.mpr hx).trans_lt ?_
  have h := support_exp_lower (c := -1) 8 (by decide) (by norm_num)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  norm_num at h
  linarith only [h]

theorem driven_early {S : Finset RefGrid} {A B : Spectrum}
    (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (la : supportLap A = A) (lb : supportLap B = (2:ℝ) • B) (ma : mass A = m)
    (hn : 0 ≤ n) (hl : 0 ≤ l) (floor : l ≤ L) (test : EarlyGuard m l s u v) :
    ∀ t r, DrivenPartition m n L t r → 2 ≤ r + mass (drivenPath A B t) := by
  obtain ⟨hs, cap, hu, hv, bound, edge, gap⟩ := test
  have hm := (mass_nonneg A).trans ma.le
  have test' : OrderGuard m (l/6) s u v := by
    refine ⟨hs, cap, hu, hv, bound, ?_⟩
    have rescale (x y : ℝ) (h : 6 < l/9*x*y) : 1 < l/6/9*x*y := by linarith only [h]
    exact rescale _ _ gap
  have scaled := order_gap hm (n := 0) le_rfl (by positivity)
    (div_le_div_of_nonneg_right floor (by norm_num : (0:ℝ) ≤ 6)) test'
  have big : 6 < (drivenR L 0 - drivenR L s) * Real.exp (drivenK m 0 s) := by
    unfold drivenR tailLoss at scaled ⊢
    linarith only [scaled]
  intro t r path
  have reduced := reduced_partition hm hn (hl.trans floor) path
  obtain ⟨_, hr, paid⟩ := before_cut hm le_rfl (hl.trans floor) hs.le reduced
  have first := driven_floor sa sb la lb t
  rw [ma] at first
  by_cases enough : 2 ≤ m * Real.exp (-t)
  · exact enough.trans (first.trans (le_add_of_nonneg_left hr))
  have late : s ≤ t := by
    by_contra! h
    apply enough
    have bot := support_exp_lower (c := -s) 256 (by decide) (by norm_num; linarith only [cap])
    norm_num only [Nat.cast_ofNat] at bot
    rw [neg_div, ← sub_eq_add_neg] at bot
    exact edge.trans (mul_le_mul_of_nonneg_left
      ((bound.trans bot).trans (Real.exp_le_exp.mpr (neg_le_neg h.le))) hm)
  rw [min_eq_right late] at paid
  have small : drivenK m 0 t ≤ 1 := by
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ m * Real.exp (-t)) (not_le.mp enough).le 2
    unfold drivenK tailCost
    linarith only [sq]
  have last : 6 < r * 3 :=
    (big.trans_le paid).trans_le (mul_le_mul_of_nonneg_left (exp_small small).le hr)
  linarith only [last, mass_nonneg (drivenPath A B t)]

end PeriodicFlow
