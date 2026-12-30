import OneBit.Decay
import OneBit.Plan

/-! # The pulse when demand arrives

Using only nonnegativity at the start of production, the comparison
puts the metabolite at or above 0.8005 after 1.53 time units. It accounts
for the initial delay while enzyme builds up. For the upper bound, one
time unit of sustained demand suffices.
-/

namespace OneBit
open MissingBit Set
noncomputable section

/-- The fraction of the initial deficit remaining in the enzyme comparison curve. -/
private def lag (s t : ℝ) : ℝ := Real.exp (-(8.126) * (t - s))

private theorem lag_balance (s : ℝ) :
    Balance (lag s) (fun t => -(8.126) * lag s t) := by
  have hc : Continuous (lag s) := by unfold lag; fun_prop
  have hv : Continuous (fun t => -(8.126) * lag s t) := by fun_prop
  refine ⟨hc.continuousOn, hv.intervalIntegrable _ _, ?_⟩
  intro a _ b _
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hv.intervalIntegrable a b)
  intro t _
  have hd := ((hasDerivAt_id' t).sub_const s).const_mul (-(8.126))
  unfold lag
  simpa [mul_comm] using hd.exp

/-- The limiting enzyme level in the lower comparison. -/
private def enzymeLevel : ℝ := (72 / 5) / (8.126)

/-- The comparison equation for M has decay 2.066 and limiting input 0.99 enzymeLevel. -/
private def target : ℝ := (99 / 100) * enzymeLevel / (2.066)

/-- The difference between the two decay rates determines the lag correction. -/
private def lagScale : ℝ := (99 / 100) * enzymeLevel / (8.126 - 2.066)

/-- Ten terms of the exponential series suffice to keep the extra 0.0005 margin. -/
private theorem lower_margin {t s : ℝ} (h : 1.53 ≤ t - s) :
    0.8005 ≤ target - (target + lagScale) * Real.exp (-(2.066) * (t - s)) := by
  have bound : Real.exp (-(2.066) * (t - s)) ≤ 0.0426 := by
    apply (Real.exp_le_exp.mpr (show -(2.066) * (t - s) ≤ -((2.066) * (1.53))
      by linarith)).trans
    apply (exp_bound _ 10 (by norm_num) (by norm_num)).trans
    norm_num [Finset.sum_range_succ, Nat.factorial]
  unfold target lagScale enzymeLevel
  linarith

/-- An upper comparison starting at 1.86 falls below 1.2 in one time unit. -/
private theorem upper_margin {t τ : ℝ} (h : 1 ≤ t - τ) :
    Real.exp (-(46 / 25) * (t - τ)) ≤ 2 / 9 := by
  apply (Real.exp_le_exp.mpr (show -(46 / 25) * (t - τ) ≤ -(46 / 25) by linarith)).trans
  apply (exp_bound _ 3 (by norm_num) (by norm_num)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

variable {p : Plant} {x₀ : State} {x : ℝ → State} {s : ℝ} {d : ℝ → ℝ}

/-- The enzyme decay coefficient is at most 8.126 throughout production. -/
private theorem pulse_enzyme (hi : Initial x₀) (hd : Demand d)
    (hx : Run p d (fixed (pulse s)) x₀ x) (hs : s ∈ horizon)
    {t : ℝ} (ht : t ∈ horizon) (hst : s ≤ t) :
    enzymeLevel * (1 - lag s t) ≤ x t 2 := by
  have bound := decay_lower (hx.toIntegralSolution.coord 2) hs ht hst
    (k := 8.126) (c := enzymeLevel) (by norm_num) (by
      intro u hu
      have hu' : u ∈ horizon := ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩
      have hg := growth_cap hi hd (pulse_schedule s) hx hu'
      change _ ≤ pulse s u - (p.decay + growth p (x u)) * x u 2
      rw [pulse, ite_eq_right (not_lt.mpr hu.1.le)]
      unfold enzymeLevel
      linarith [mul_le_mul_of_nonneg_right (add_le_add p.hdecay.2 hg) (hx.enzyme u hu')])
  have pos := mul_nonneg (hx.enzyme s hs) (Real.exp_pos (-(8.126) * (t - s))).le
  unfold lag
  linarith

/-- Subtracting a decaying correction cancels the lag in the lower rate bound. -/
private theorem corrected_rate (hi : Initial x₀) (hd : Demand d)
    (hx : Run p d (fixed (pulse s)) x₀ x) (hs : s ∈ horizon)
    {t : ℝ} (ht : t ∈ horizon) (hst : s ≤ t) :
    (2.066) * (target - (x t 3 + -lagScale * lag s t)) ≤
      rhs p d (fixed (pulse s)) t (x t) 3 + -lagScale * (-(8.126) * lag s t) := by
  have hp := hx.bounds hd (pulse_schedule s).policy hi t ht
  have hg := growth_cap hi hd (pulse_schedule s) hx ht
  have hr := (removal_bounds p (hd.2 t ht) (hp 3).1).2
  have he := pulse_enzyme hi hd hx hs ht hst
  change _ ≤ p.a * x t 2 - (p.b + growth p (x t)) * x t 3 - removal p (d t) (x t 3)
    + -lagScale * (-(8.126) * lag s t)
  unfold target lagScale
  unfold enzymeLevel at he ⊢
  linarith [mul_le_mul_of_nonneg_right p.ha.1 (hp 2).1,
    mul_le_mul_of_nonneg_right (add_le_add p.hb.2 hg) (hp 3).1]

/-- The pulse gives the same lower guarantee for every admissible demand. -/
theorem pulse_floor (hi : Initial x₀) (hd : Demand d)
    (hx : Run p d (fixed (pulse s)) x₀ x) (hs : s ∈ horizon)
    {t : ℝ} (ht : t ∈ horizon) (hgap : 1.53 ≤ t - s) :
    0.8005 ≤ x t 3 := by
  have hst : s ≤ t := by linarith
  have adjusted := (hx.toIntegralSolution.coord 3).add ((lag_balance s).mul (-lagScale))
  have lower := decay_lower adjusted hs ht hst (k := 2.066) (c := target)
    (by norm_num) (fun u hu => corrected_rate hi hd hx hs
      ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩ hu.1.le)
  have at_start : lag s s = 1 := by simp [lag]
  rw [at_start] at lower
  have hm := (hx.bounds hd (pulse_schedule s).policy hi s hs 3).1
  have hstart := mul_nonneg hm (Real.exp_pos (-(2.066) * (t - s))).le
  have scale : 0 ≤ lagScale := by norm_num [lagScale, enzymeLevel]
  have correction := mul_nonneg scale (show 0 ≤ lag s t from (Real.exp_pos _).le)
  linarith [lower_margin hgap]

variable {α τ : ℝ}

/-- Once demand is on, metabolite loss terms total at least 1.84 times its level. -/
private theorem loaded_ceiling (hi : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (ht : τ ∈ Icc 1 2) (hx : Run p (load α τ true) (fixed (pulse s)) x₀ x)
    {t : ℝ} (h : t ∈ horizon) (hg : 1 ≤ t - τ) : x t 3 ≤ 6 / 5 := by
  have hd := demand_load ha τ true
  have hv := pulse_schedule s
  have hτ : τ ∈ horizon := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have bound := decay_upper (hx.toIntegralSolution.coord 3) hτ h
    (by linarith) (k := 46 / 25) (c := 1) (by norm_num) (by
      intro u hu
      have hu' : u ∈ horizon := ⟨hτ.1.trans hu.1.le, hu.2.le.trans h.2⟩
      have hp := hx.bounds hd hv.policy hi u hu'
      have hm := (hp 3).1
      have loss := stepped_loss p ha ⟨hm, m_cap hi hd hv hx u hu'⟩
      change p.a * x u 2 - (p.b + growth p (x u)) * x u 3 -
        removal p (load α τ true u) (x u 3) ≤ _
      rw [show load α τ true u = α by simp [load, hu.1.le]]
      linarith [mul_le_mul_of_nonneg_right p.ha.2 (hp 2).1,
        enzyme_cap hi hd hv hx u hu',
        mul_le_mul_of_nonneg_right (add_le_add p.hb.1 (growth_bounds p hp).1) hm])
  have init := mul_le_mul_of_nonneg_right (m_cap hi hd hv hx τ hτ)
    (Real.exp_pos (-(46 / 25) * (t - τ))).le
  linarith [upper_margin hg]

/-- Maximum production after s keeps the loaded trajectory in the band
through time 25 whenever the lead time is at least 1.53. -/
theorem loaded_band {p : Plant} {x₀ : State} {α τ s H : ℝ} {x : ℝ → State}
    (hi : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (ht : τ ∈ Icc 1 2) (hs : 0 ≤ s) (hH : H ∈ Icc 3 4)
    (hgap : 1.53 ≤ H - s)
    (hx : Run p (load α τ true) (fixed (pulse s)) x₀ x) : Band x H 25 := by
  have hs' : s ∈ horizon := ⟨hs, by linarith [hH.2]⟩
  intro t h
  have ht' : t ∈ horizon := ⟨by linarith [h.1, hH.1], h.2⟩
  have floor := pulse_floor hi (demand_load ha τ true) hx hs' ht' (by linarith [h.1])
  exact ⟨by linarith, loaded_ceiling hi ha ht hx ht' (by linarith [ht.2, h.1, hH.1])⟩

end
end OneBit
