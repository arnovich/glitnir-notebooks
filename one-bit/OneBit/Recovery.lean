import OneBit.Decay
import OneBit.Plan

/-! # The unloaded continuation

The pause reduces the enzyme level before production resumes. From H onward,
the enzyme ceiling controls the upper bound on M. For the lower bound we
track M + 0.14 E, since production reaches the metabolite through the enzyme.
-/

namespace OneBit
open Set MissingBit

variable {p : Plant} {x₀ : State} {α τ s T H : ℝ} {x : ℝ → State}

/-- A pause of at least 0.24 units reduces the enzyme ceiling to one. -/
theorem enzyme_restart (hi : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hT : T ∈ horizon) (hH : H ∈ horizon) (hgap : 0.24 ≤ H - T)
    (hx : Run p (load α τ false) (fixed (rest s T H)) x₀ x) : x H 2 ≤ 1 := by
  have hp := hx.bounds (demand_load ha τ false) (rest_schedule s T H).policy hi
  have decline := decay_upper (hx.toIntegralSolution.coord 2) hT hH (by linarith)
    (k := 198 / 25) (c := 0) (by norm_num) (by
      intro t ht
      have ht' : t ∈ horizon := ⟨hT.1.trans ht.1.le, ht.2.le.trans hH.2⟩
      change rest s T H t - (p.decay + growth p (x t)) * x t 2 ≤ 198 / 25 * (0 - x t 2)
      rw [rest, ite_eq_right ht.1.not_gt, ite_eq_left ht.2]
      have hg := (growth_bounds p (hp t ht')).1
      linarith [mul_le_mul_of_nonneg_right (add_le_add p.hdecay.1 hg) (hx.enzyme t ht')])
  have half : Real.exp (-(198 / 25) * (H - T)) ≤ 1 / 2 := by
    refine (Real.exp_le_exp.mpr (show -(198 / 25) * (H - T) ≤ -1 by linarith)).trans ?_
    simpa [Finset.sum_range_succ, one_add_one_eq_two] using exp_bound 1 2 (by norm_num) (by decide)
  have he : x T 2 ≤ 2 := (hp T hT 2).2
  linarith [mul_le_mul he half (Real.exp_nonneg _) (by norm_num)]

/-- A comparison curve starting below its equilibrium stays below it. -/
private theorem ceiling {f r : ℝ → ℝ} (h : Balance f r) {k c t : ℝ}
    (hH : H ∈ horizon) (ht : t ∈ Icc H 25) (hk : 0 ≤ k) (start : f H ≤ c)
    (rate : ∀ u ∈ Ioo H t, r u ≤ k * (c - f u)) : f t ≤ c := by
  have ht' : t ∈ horizon := ⟨hH.1.trans ht.1, ht.2⟩
  apply (decay_upper h hH ht' ht.1 hk rate).trans
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr start) (Real.exp_nonneg _))

/-- The restarted input of 9 gives the ceiling 9 / 7.92 = 25 / 22. -/
private theorem restarted_enzyme (hT : T ≤ H) (hH : H ∈ horizon)
    (hx : Run p (load α τ false) (fixed (rest s T H)) x₀ x)
    (hp : ∀ t ∈ horizon, Physical (x t)) (hE : x H 2 ≤ 1) :
    ∀ t ∈ Icc H 25, x t 2 ≤ 25 / 22 := by
  intro t ht
  apply ceiling (hx.toIntegralSolution.coord 2) hH ht (k := 198 / 25)
    (by norm_num) (hE.trans (by norm_num))
  intro u hu
  have hu' : u ∈ horizon := ⟨hH.1.trans hu.1.le, hu.2.le.trans ht.2⟩
  change rest s T H u - (p.decay + growth p (x u)) * x u 2 ≤ 198 / 25 * (25 / 22 - x u 2)
  rw [rest, ite_eq_right (hT.trans hu.1.le).not_gt, ite_eq_right hu.1.not_gt]
  have hg := (growth_bounds p (hp u hu')).1
  linarith [mul_le_mul_of_nonneg_right (add_le_add p.hdecay.1 hg) (hx.enzyme u hu')]

/-- At zero demand, the weighted rate is at least 1.26 − 1.062 (M + 0.14 E). -/
private theorem weighted_rate {z : State} (hz : Physical z) :
    63 / 50 - 531 / 500 * (z 3 + 7 / 50 * z 2) ≤
      field p 0 9 z 3 + 7 / 50 * field p 0 9 z 2 := by
  have hg := (growth_bounds p hz).2
  change _ ≤ p.a * z 2 - (p.b + growth p z) * z 3 - removal p 0 (z 3) +
    7 / 50 * (9 - (p.decay + growth p z) * z 2)
  simp only [removal, zero_mul, zero_div, sub_zero]
  linarith [mul_le_mul_of_nonneg_right p.ha.1 (hz 2).1,
    mul_le_mul_of_nonneg_right (add_le_add p.hb.2 hg) (hz 3).1,
    mul_le_mul_of_nonneg_right (add_le_add p.hdecay.2 hg) (hz 2).1, (hz 2).1]

/-- The three bounds at H suffice to keep the unloaded run in range through time 25. -/
theorem rest_band (hi : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hT : T ≤ H) (hH : H ∈ horizon)
    (hx : Run p (load α τ false) (fixed (rest s T H)) x₀ x)
    (hE : x H 2 ≤ 1) (hm : x H 3 ≤ 6 / 5) (hr : 24 / 25 ≤ x H 3 + 7 / 50 * x H 2) :
    Band x H 25 := by
  have hp := hx.bounds (demand_load ha τ false) (rest_schedule s T H).policy hi
  have he := restarted_enzyme hT hH hx hp hE
  have hM := hx.toIntegralSolution.coord 3
  intro t ht
  have ht' : t ∈ horizon := ⟨hH.1.trans ht.1, ht.2⟩
  constructor
  · have hR := hM.add ((hx.toIntegralSolution.coord 2).mul (7 / 50))
    have low := decay_lower hR hH ht' ht.1 (k := 531 / 500) (c := 24 / 25)
      (by norm_num) (by
        intro u hu
        have hu' : u ∈ horizon := ⟨hH.1.trans hu.1.le, hu.2.le.trans ht.2⟩
        have hv : rest s T H u = 9 := by
          rw [rest, ite_eq_right (hT.trans hu.1.le).not_gt, ite_eq_right hu.1.not_gt]
        change _ ≤ field p 0 (rest s T H u) (x u) 3 + 7 / 50 * field p 0 (rest s T H u) (x u) 2
        rw [hv]
        exact le_trans (by linarith) (weighted_rate (p := p) (hp u hu')))
    have hpos := mul_nonneg (sub_nonneg.mpr hr) (Real.exp_nonneg (-(531 / 500) * (t - H)))
    linarith [he t ht]
  · apply ceiling hM hH ht (k := 99 / 100) (by norm_num) hm
    intro u hu
    have hu' : u ∈ horizon := ⟨hH.1.trans hu.1.le, hu.2.le.trans ht.2⟩
    have hg := (growth_bounds p (hp u hu')).1
    change p.a * x u 2 - (p.b + growth p (x u)) * x u 3 - removal p 0 (x u 3) ≤ _
    simp only [removal, zero_mul, zero_div, sub_zero]
    linarith [he u ⟨hu.1.le, hu.2.le.trans ht.2⟩,
      mul_le_mul_of_nonneg_right p.ha.2 (hx.enzyme u hu'),
      mul_le_mul_of_nonneg_right (add_le_add p.hb.1 hg) (hp u hu' 3).1]

end OneBit
