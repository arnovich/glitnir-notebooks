import OneBit.Carry
import OneBit.Envelopes
import OneBit.Exp

/-! # The reading with immediate production

At time two, subtract the guaranteed enzyme contribution from the upper
bound on the weighted state. From then on the load is active for every
allowed step time, so we can bound the metabolite directly.
-/

namespace OneBit
open MissingBit Set

/-- The coefficient of the exponential in the weighted ceiling is negative. -/
private theorem at_two {z : State} (hw : weight 0.14575 z ≤ upper 0 2)
    (he : 1.765 ≤ z 2) : z 3 ≤ 1.784 := by
  have tail : 0.138 ≤ Real.exp (-(0.99 * 2)) :=
    le_trans (by norm_num [lo]) (lo_le (by norm_num))
  simp only [upper, weight, sub_zero] at hw
  linarith

/-- The loaded reading at 3.42 when the common pulse starts at zero. -/
theorem immediate_bound {p : Plant} {x₀ : State} {α τ : ℝ} {x : ℝ → State}
    (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (htau : τ ∈ Icc 1 2)
    (hx : Run p (load α τ true) (fixed (pulse 0)) x₀ x) : x 3.42 3 ≤ 1.0515 := by
  have hd := demand_load ha τ true
  have hv := pulse_schedule 0
  have h2 : (2 : ℝ) ∈ horizon := by norm_num [horizon]
  have hT : (3.42 : ℝ) ∈ horizon := by norm_num [horizon]
  have hw := pulse_upper h0 hd hx start_mem h2 h2.1
  have he := enzyme_ready h0 hd hv hx start_mem h2 (by norm_num)
    (fun t ht => ite_eq_right ht.1.not_gt)
  have seed := at_two hw he
  let c : ℝ := 1.01 * (20 / 11) / 1.848
  have bound := decay_upper (hx.toIntegralSolution.coord 3) h2 hT (by norm_num)
    (k := 1.848) (c := c) (by norm_num) (by
      intro t ht
      have ht' := between h2 hT ht
      have hp := hx.bounds hd hv.policy h0 t ht'
      have hg := (growth_bounds p hp).1
      have on : load α τ true t = α := by simp [load, htau.2.trans ht.1.le]
      change p.a * x t 2 - (p.b + growth p (x t)) * x t 3 -
        removal p (load α τ true t) (x t 3) ≤ 1.848 * (c - x t 3)
      rw [on]
      unfold c
      linarith only [mul_le_mul_of_nonneg_right p.ha.2 (hp 2).1,
        enzyme_cap h0 hd hv hx t ht', mul_le_mul_of_nonneg_right (add_le_add p.hb.1 hg) (hp 3).1,
        (hp 3).1, stepped_loss p ha ⟨(hp 3).1, m_cap h0 hd hv hx t ht'⟩])
  have tail : Real.exp (-1.848 * (3.42 - 2)) ≤ 0.0726 := by
    rw [neg_mul]
    exact (le_hi (by norm_num)).trans (by norm_num [hi])
  apply bound.trans
  have start := mul_le_mul_of_nonneg_right (sub_le_sub_right seed c)
    (Real.exp_nonneg (-1.848 * (3.42 - 2)))
  unfold c at start ⊢
  linarith only [start, tail]

end OneBit
