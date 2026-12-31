import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Find

/-! Bracketing the least accepted order. No monotonicity of acceptance is needed. -/
noncomputable section
namespace PeriodicFlow
open Filter Topology

theorem log_factorial_ge (r : ℕ) :
    (r : ℝ) * Real.log r - r ≤ Real.log (r.factorial : ℝ) := by
  rcases eq_or_ne r 0 with h | h
  · simp [h]
  have hr : 0 < (r : ℝ) := by positivity
  have hf : 0 < (r.factorial : ℝ) := by positivity
  have b := Real.log_le_log (div_pos (pow_pos hr r) hf)
    (Real.pow_div_factorial_le_exp _ hr.le r)
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at b
  linarith

open Classical in
/-- Least passing order, defaulting to zero only if there are no passing orders. -/
def minimumOrder (P : ℕ → Prop) : ℕ :=
  if h : ∃ n, P n then Nat.find h else 0

theorem minimumOrder_spec {P : ℕ → Prop} (h : ∃ n, P n) :
    P (minimumOrder P) ∧ ∀ n, P n → minimumOrder P ≤ n := by
  classical
  rw [minimumOrder, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun _ hn => Nat.find_min' h hn⟩

theorem minimum_order_law {P : ℝ → ℕ → Prop} {S : ℝ → ℝ}
    (hs : Tendsto S atTop atTop)
    (lo : ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ a in atTop, ∀ n : ℕ, (n:ℝ) ≤ c * S a → ¬ P a n)
    (hi : ∀ c : ℝ, 1 < c → ∀ᶠ a in atTop, P a ⌈c * S a⌉₊) :
    Tendsto (fun a => (minimumOrder (P a) : ℝ) / S a) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c, hc, hc'⟩ := exists_between (max_lt hb zero_lt_one)
    filter_upwards [lo c ((le_max_right _ _).trans_lt hc) hc', hi 2 (by norm_num),
      hs.eventually (eventually_gt_atTop 0)] with a hl hu ha
    apply lt_div_iff₀ ha |>.2
    exact (mul_lt_mul_of_pos_right ((le_max_left _ _).trans_lt hc) ha).trans
      (lt_of_not_ge fun h => hl _ h (minimumOrder_spec ⟨_, hu⟩).1)
  · intro b hb
    obtain ⟨c, hc, hc'⟩ := exists_between hb
    have hc0 : 0 < c := by linarith
    filter_upwards [hi c hc, hs.eventually (eventually_gt_atTop 0),
      hs.eventually (eventually_gt_atTop (1 / (b - c)))] with a hu ha ha'
    have h₁ := (div_lt_iff₀ (sub_pos.mpr hc')).mp ha'
    have h₂ : (minimumOrder (P a) : ℝ) ≤ ⌈c * S a⌉₊ :=
      Nat.cast_le.mpr ((minimumOrder_spec ⟨_, hu⟩).2 _ hu)
    apply (div_lt_iff₀ ha).mpr
    exact (h₂.trans_lt (Nat.ceil_lt_add_one (mul_pos hc0 ha).le)).trans (by linarith)

end PeriodicFlow
