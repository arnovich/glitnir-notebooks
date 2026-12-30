import OneBit.Carry
import OneBit.Decay
import OneBit.Envelopes
import OneBit.Plan

/-! # An upper bound for the loaded reading

At the later of time 2 and the start of production, both the demand
and the production pulse are on. From then on the stronger removal
bound lets us increase the weight of the enzyme from 0.14575 to 0.1664.
The difference costs just 0.02065 times the enzyme level at that instant.
-/

namespace OneBit
open MissingBit Set
noncomputable section

/-- If the pulse starts late, the initial enzyme has almost disappeared
by the time we change the weight. Otherwise the general ceiling suffices. -/
private theorem enzyme_at_change {p : Plant} {x₀ : State} {s : ℝ} {x : ℝ → State}
    {d : ℝ → ℝ} (h0 : Initial x₀) (hd : Demand d) (hs : s ∈ horizon)
    (hx : Run p d (fixed (pulse s)) x₀ x) :
    x (max 2 s) 2 ≤ if 2 ≤ s then 0.01 else 20 / 11 := by
  have hv := pulse_schedule s
  split
  · rename_i h
    rw [max_eq_right h]
    have decline := decay_upper (hx.toIntegralSolution.coord 2) start_mem hs hs.1
      (k := 198 / 25) (c := 0) (by norm_num) (by
        intro t ht
        have ht' := between start_mem hs ht
        have hg := (growth_bounds p (hx.bounds hd hv.policy h0 t ht')).1
        change pulse s t - (p.decay + growth p (x t)) * x t 2 ≤ 198 / 25 * (0 - x t 2)
        rw [pulse, ite_eq_left ht.2]
        linarith [mul_le_mul_of_nonneg_right (add_le_add p.hdecay.1 hg) (hx.enzyme t ht')])
    have tail : Real.exp (-(198 / 25) * (s - 0)) ≤ 1 / 102 := by
      apply (Real.exp_le_exp.mpr (show -(198 / 25) * (s - 0) ≤ -15 by linarith)).trans
      apply (exp_bound 15 3 (by norm_num) (by norm_num)).trans
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hx.toIntegralSolution.start] at decline
    linarith [mul_le_mul h0.e.2 tail (Real.exp_nonneg _) (by norm_num)]
  · rename_i h
    rw [max_eq_left (le_of_not_ge h)]
    exact enzyme_cap h0 hd hv hx 2 (by norm_num [horizon])

/-- Propagate the weighted bound from the change of weight to the reading,
then subtract the guaranteed enzyme contribution at the reading. -/
def readingBound (s T : ℝ) : ℝ :=
  let u := max 2 s
  (0.1664 * 14.4 / 1.848) * (1 - Real.exp (-(1.848 * (T - u)))) +
    (upper s u + 0.02065 * (if 2 ≤ s then 0.01 else 20 / 11)) *
      Real.exp (-(1.848 * (T - u))) - 0.1664 * 1.765

/-- The upper bound holds for every permitted arrival time and step amplitude. -/
theorem reading_bound {p : Plant} {x₀ : State} {α τ s T : ℝ} {x : ℝ → State}
    (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (htau : τ ∈ Icc 1 2)
    (hs : s ∈ horizon) (ht : T ∈ horizon) (h2 : 2 ≤ T) (hgap : 1.2 ≤ T - s)
    (hx : Run p (load α τ true) (fixed (pulse s)) x₀ x) : x T 3 ≤ readingBound s T := by
  let u := max 2 s
  have hsu : s ≤ u := le_max_right _ _
  have huT : u ≤ T := max_le h2 (by linarith)
  have hu : u ∈ horizon := ⟨hs.1.trans hsu, huT.trans ht.2⟩
  have hτ : τ ≤ u := htau.2.trans (le_max_left _ _)
  have hd := demand_load ha τ true
  have hv := pulse_schedule s
  have start : weight 0.1664 (x u) ≤ upper s u +
      0.02065 * (if 2 ≤ s then 0.01 else 20 / 11) := by
    have coarse := pulse_upper h0 hd hx hs hu hsu
    have enzyme : x u 2 ≤ if 2 ≤ s then 0.01 else 20 / 11 :=
      enzyme_at_change h0 hd hs hx
    unfold weight at coarse ⊢
    linarith
  have bound := decay_upper (weight_balance hx 0.1664) hu ht huT
    (k := 1.848) (c := 0.1664 * 14.4 / 1.848) (by norm_num) (by
      intro t h
      have rate := weight_step h0 ha hv hx (between hu ht h) (hτ.trans h.1.le)
      rw [pulse, ite_eq_right (hsu.trans h.1.le).not_gt] at rate
      linarith)
  have ready := enzyme_ready h0 hd hv hx hs ht hgap (by
    intro t h
    exact ite_eq_right h.1.not_gt)
  rw [neg_mul] at bound
  have carry := mul_le_mul_of_nonneg_right start (Real.exp_nonneg (-(1.848 * (T - u))))
  dsimp only [readingBound]
  unfold weight at bound carry
  linarith only [bound, carry, ready]

end
end OneBit
