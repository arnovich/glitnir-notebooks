import OneBit.Decay
import OneBit.Plan

/-! # Bounds during the common pulse

The weighted level M + c E absorbs the delay between production and
metabolite supply. We use c = 0.14 for a lower bound without demand,
c = 0.14575 for a general upper bound and c = 0.1664 when the step is on.
-/

namespace OneBit
open MissingBit Set
noncomputable section

def weight (c : ℝ) (z : State) : ℝ := z 3 + c * z 2

def wRate (c : ℝ) (p : Plant) (d v : ℝ → ℝ) (x : ℝ → State) (t : ℝ) : ℝ :=
  weight c (rhs p d (fixed v) t (x t))

variable {p : Plant} {x₀ : State} {x : ℝ → State} {d v : ℝ → ℝ} {α τ s T : ℝ}

theorem weight_balance (hx : Run p d (fixed v) x₀ x) (c : ℝ) :
    Balance (fun t => weight c (x t)) (wRate c p d v x) :=
  (hx.toIntegralSolution.coord 3).add ((hx.toIntegralSolution.coord 2).mul c)

theorem weight_floor (hi : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hv : Schedule v) (hx : Run p (load α τ false) (fixed v) x₀ x) {t : ℝ} (ht : t ∈ horizon) :
    0.14 * v t - 1.056 * weight 0.14 (x t) ≤ wRate 0.14 p (load α τ false) v x t := by
  have hp := hx.bounds (demand_load ha τ false) hv.policy hi t ht
  have hg := growth_cap hi (demand_load ha τ false) hv hx ht
  have hm := mul_le_mul_of_nonneg_right (add_le_add p.hb.2 hg) (hp 3).1
  have he := mul_le_mul_of_nonneg_right (add_le_add p.hdecay.2 hg) (hp 2).1
  have hzero : removal p (load α τ false t) (x t 3) = 0 := by simp [removal, load]
  change 0.14 * v t - 1.056 * (x t 3 + 0.14 * x t 2) ≤
    p.a * x t 2 - (p.b + growth p (x t)) * x t 3 - removal p (load α τ false t) (x t 3) +
    0.14 * (v t - (p.decay + growth p (x t)) * x t 2)
  linarith [mul_le_mul_of_nonneg_right p.ha.1 (hp 2).1, (hp 2).1]

theorem weight_ceiling (hi : Initial x₀) (hd : Demand d) (hv : Schedule v)
    (hx : Run p d (fixed v) x₀ x) {t : ℝ} (ht : t ∈ horizon) :
    wRate 0.14575 p d v x t ≤ 0.14575 * v t - 0.99 * weight 0.14575 (x t) := by
  have hp := hx.bounds hd hv.policy hi t ht
  have hg := (growth_bounds p hp).1
  have hm := mul_le_mul_of_nonneg_right (add_le_add p.hb.1 hg) (hp 3).1
  have he := mul_le_mul_of_nonneg_right (add_le_add p.hdecay.1 hg) (hp 2).1
  change p.a * x t 2 - (p.b + growth p (x t)) * x t 3 - removal p (d t) (x t 3) +
    0.14575 * (v t - (p.decay + growth p (x t)) * x t 2) ≤
    0.14575 * v t - 0.99 * (x t 3 + 0.14575 * x t 2)
  linarith [mul_le_mul_of_nonneg_right p.ha.2 (hp 2).1, (hp 2).1,
    (removal_bounds p (hd.2 t ht) (hp 3).1).1]

/-- The demand adds at least 0.858 to the loss coefficient, giving 1.848 in total. -/
theorem weight_step (hi : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hv : Schedule v)
    (hx : Run p (load α τ true) (fixed v) x₀ x) {t : ℝ} (ht : t ∈ horizon) (ht' : τ ≤ t) :
    wRate 0.1664 p (load α τ true) v x t ≤ 0.1664 * v t - 1.848 * weight 0.1664 (x t) := by
  have hd := demand_load ha τ true
  have hp := hx.bounds hd hv.policy hi t ht
  have hg := (growth_bounds p hp).1
  have hm := mul_le_mul_of_nonneg_right (add_le_add p.hb.1 hg) (hp 3).1
  have he := mul_le_mul_of_nonneg_right (add_le_add p.hdecay.1 hg) (hp 2).1
  have hd' : load α τ true t = α := by simp [load, ht']
  have loss := stepped_loss p ha ⟨(hp 3).1, m_cap hi hd hv hx t ht⟩
  change p.a * x t 2 - (p.b + growth p (x t)) * x t 3 - removal p (load α τ true t) (x t 3) +
    0.1664 * (v t - (p.decay + growth p (x t)) * x t 2) ≤
    0.1664 * v t - 1.848 * (x t 3 + 0.1664 * x t 2)
  rw [hd']
  linarith [mul_le_mul_of_nonneg_right p.ha.2 (hp 2).1, (hp 2).1, (hp 3).1]

theorem between {a b t : ℝ} (ha : a ∈ horizon) (hb : b ∈ horizon)
    (ht : t ∈ Ioo a b) : t ∈ horizon :=
  ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩

def lower (s t : ℝ) : ℝ :=
  0.737 * Real.exp (-(1.056 * t)) + 0.14 * 14.4 / 1.056 * (1 - Real.exp (-(1.056 * (t - s))))

def upper (s t : ℝ) : ℝ :=
  1.549 * Real.exp (-(0.99 * t)) + 0.14575 * 14.4 / 0.99 * (1 - Real.exp (-(0.99 * (t - s))))

private theorem split_exp (k s t : ℝ) :
    Real.exp (-(k * t)) = Real.exp (-(k * s)) * Real.exp (-k * (t - s)) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem pulse_lower (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hx : Run p (load α τ false) (fixed (pulse s)) x₀ x)
    (hs : s ∈ horizon) (ht : T ∈ horizon) (hst : s ≤ T) :
    lower s T ≤ weight 0.14 (x T) := by
  have bal := weight_balance hx 0.14
  have seed : 0.737 ≤ weight 0.14 (x 0) := by
    rw [hx.toIntegralSolution.start]
    unfold weight
    linarith [h0.e.1, h0.m.1]
  have pre := decay_lower bal start_mem hs hs.1 (k := 1.056) (c := 0) (by norm_num) (by
    intro t h
    have r := weight_floor h0 ha (pulse_schedule s) hx (between start_mem hs h)
    rw [pulse, ite_eq_left h.2] at r
    linarith)
  have pre' : 0.737 * Real.exp (-(1.056 * s)) ≤ weight 0.14 (x s) := by
    simp only [sub_zero, zero_add, neg_mul] at pre
    exact (mul_le_mul_of_nonneg_right seed (Real.exp_nonneg _)).trans pre
  have tail := decay_lower bal hs ht hst (k := 1.056) (c := 0.14 * 14.4 / 1.056)
    (by norm_num) (by
      intro t h
      have r := weight_floor h0 ha (pulse_schedule s) hx (between hs ht h)
      rw [pulse, ite_eq_right h.1.not_gt] at r
      linarith)
  unfold lower
  rw [split_exp 1.056 s T, ← neg_mul _ (T - s)]
  linarith [mul_le_mul_of_nonneg_right pre' (Real.exp_nonneg (-1.056 * (T - s)))]

theorem pulse_upper (h0 : Initial x₀) (hd : Demand d) (hx : Run p d (fixed (pulse s)) x₀ x)
    (hs : s ∈ horizon) (ht : T ∈ horizon) (hst : s ≤ T) :
    weight 0.14575 (x T) ≤ upper s T := by
  have bal := weight_balance hx 0.14575
  have seed : weight 0.14575 (x 0) ≤ 1.549 := by
    rw [hx.toIntegralSolution.start]
    unfold weight
    linarith [h0.e.2, h0.m.2]
  have pre := decay_upper bal start_mem hs hs.1 (k := 0.99) (c := 0) (by norm_num) (by
    intro t h
    have r := weight_ceiling h0 hd (pulse_schedule s) hx (between start_mem hs h)
    rw [pulse, ite_eq_left h.2] at r
    linarith)
  have pre' : weight 0.14575 (x s) ≤ 1.549 * Real.exp (-(0.99 * s)) := by
    simp only [sub_zero, zero_add, neg_mul] at pre
    exact pre.trans (mul_le_mul_of_nonneg_right seed (Real.exp_nonneg _))
  have tail := decay_upper bal hs ht hst (k := 0.99) (c := 0.14575 * 14.4 / 0.99)
    (by norm_num) (by
      intro t h
      have r := weight_ceiling h0 hd (pulse_schedule s) hx (between hs ht h)
      rw [pulse, ite_eq_right h.1.not_gt] at r
      linarith)
  unfold upper
  rw [split_exp 0.99 s T, ← neg_mul _ (T - s)]
  linarith [mul_le_mul_of_nonneg_right pre' (Real.exp_nonneg (-0.99 * (T - s)))]

end
end OneBit
