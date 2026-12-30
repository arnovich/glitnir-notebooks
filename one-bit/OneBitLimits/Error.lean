import MissingBit

/-! # A limit on separation before the tracking window

At the weakest admitted step and strongest saturation, the upper limit
on production constrains how far apart the two possible readings can be.
The bounds below apply to every measurable schedule, including one
designed with full knowledge of the plant and the possible step.
-/

namespace OneBitLimits
open MissingBit Set
noncomputable section

private theorem ceilingOn {f r : ℝ → ℝ} {a b L : ℝ} (h : Balance f r)
    (ha : a ∈ horizon) (hb : b ∈ horizon) (hab : a ≤ b) (init : f a ≤ L)
    (rate : ∀ t ∈ Ioo a b, L < f t → r t ≤ 0) : f b ≤ L := by
  have sub : Icc a b ⊆ horizon := Icc_subset_Icc ha.1 hb.2
  have comp := (h.cont.mono sub).lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc L
  have visits : (Icc a b ∩ f ⁻¹' Iic L).Nonempty := ⟨a, ⟨le_rfl, hab⟩, init⟩
  obtain ⟨s, hs, last⟩ := comp.exists_isGreatest visits
  have slope := (h.mul (-1)).gain (δ := 0) (sub hs.1) hb hs.1.2 (by
    intro t ht
    have h' : t ∈ Ioo a b := ⟨hs.1.1.trans_lt ht.1, ht.2⟩
    have hi : L < f t := lt_of_not_ge fun hle =>
      (not_le_of_gt ht.1) (last ⟨Ioo_subset_Icc_self h', hle⟩)
    linarith [rate t h' hi])
  have hs' : f s ≤ L := hs.2
  linarith

private def decaying (C k s t : ℝ) : ℝ := C * Real.exp (-k * (t - s))

private theorem decaying_balance (C k s : ℝ) :
    Balance (decaying C k s) (fun t => -k * decaying C k s t) := by
  have hc : Continuous (decaying C k s) := by unfold decaying; fun_prop
  have hc' : Continuous (fun t => -k * decaying C k s t) := continuous_const.mul hc
  refine ⟨hc.continuousOn, hc'.intervalIntegrable _ _, ?_⟩
  intro a _ b _
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc'.intervalIntegrable _ _)
  intro x _
  unfold decaying
  convert (((((hasDerivAt_id' x).sub_const s).const_mul (-k)).exp).const_mul C) using 1
  ring

private theorem decay_estimate {f r : ℝ → ℝ} {a b C k L : ℝ} (h : Balance f r)
    (ha : a ∈ horizon) (hb : b ∈ horizon) (hab : a ≤ b) (init : f a + C ≤ L)
    (hk : 0 ≤ k) (rate : ∀ t ∈ Ioo a b, r t ≤ k * (L - f t)) :
    f b + decaying C k a b ≤ L := by
  apply ceilingOn (h.add (decaying_balance C k a)) ha hb hab
  · simpa [decaying] using init
  intro t ht hL
  linarith [rate t ht, mul_le_mul_of_nonneg_left hL.le hk]

private theorem exp_floor (z : ℝ) (hz : -256 ≤ z) :
    (1 + z / 256) ^ 256 ≤ Real.exp z := by
  have hw : 1 + z / 256 ≤ Real.exp (z / 256) := by
    linarith [Real.add_one_le_exp (z / 256)]
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + z / 256) hw 256
  rw [← Real.exp_nat_mul] at he
  convert he using 2
  norm_num
  ring

/-- The gap starts at zero at time two. The two exponentials come from
the unloaded balance and then the forced difference balance. -/
def errorEnvelope (t : ℝ) : ℝ :=
  7775 / 10000 - 108 / 100 * Real.exp (-(1046 / 1000) * t) -
    (7775 / 10000 - 108 / 100 * Real.exp (-(1046 / 1000) * 2)) *
      Real.exp (-(1906 / 1000) * (t - 2))

@[simp] theorem errorEnvelope_start : errorEnvelope 2 = 0 := by
  simp [errorEnvelope]

private theorem exp_start : decaying (108 / 100) (1046 / 1000) 0 2 ≤ 136 / 1000 := by
  unfold decaying
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := exp_floor (1046 / 1000 * (2 - 0)) (by norm_num)
  norm_num at h
  linarith

theorem errorEnvelope_bound {t b : ℝ} (ht : t ≤ b) (hb : b ≤ 4) :
    errorEnvelope t ≤ 7775 / 10000 -
      108 / 100 * (1 + (-1046 / 1000 * b) / 256) ^ 256 -
      6415 / 10000 * (1 + (-1906 / 1000 * (b - 2)) / 256) ^ 256 := by
  have he₁ := (exp_floor (-1046 / 1000 * b) (by linarith)).trans
    (Real.exp_le_exp.mpr (by linarith : -1046 / 1000 * b ≤ -(1046 / 1000) * t))
  have he₂ := (exp_floor (-1906 / 1000 * (b - 2)) (by linarith)).trans
    (Real.exp_le_exp.mpr (by linarith : -1906 / 1000 * (b - 2) ≤ -(1906 / 1000) * (t - 2)))
  have start := exp_start
  simp only [decaying, sub_zero] at start
  have coeff : (6415 / 10000 : ℝ) ≤
      7775 / 10000 - 108 / 100 * Real.exp (-(1046 / 1000) * 2) := by linarith
  unfold errorEnvelope
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left he₁ (by norm_num)) _)
    (mul_le_mul coeff he₂ (by positivity) (by linarith))

theorem errorEnvelope_three {t : ℝ} (ht : t ≤ 3) : errorEnvelope t ≤ 637 / 1000 := by
  apply (errorEnvelope_bound ht (by norm_num)).trans
  norm_num

theorem errorEnvelope_four {t : ℝ} (ht : t ≤ 4) : errorEnvelope t ≤ 748 / 1000 := by
  apply (errorEnvelope_bound ht le_rfl).trans
  norm_num

variable {p : Plant} {x₀ : State} {v d : ℝ → ℝ} {x y : ℝ → State}

private theorem substrate_floor (hi : Initial x₀) (h : IntegralSolution (rhs p d (fixed v)) x₀ x)
    (phys : ∀ t ∈ horizon, Physical (x t)) {t : ℝ} (ht : t ∈ Icc 0 4) :
    846 / 1000 ≤ x t 0 := by
  have sum : ∀ s ∈ horizon, x s 0 + x s 1 ≤ 1002 / 1000 := by
    apply ((h.coord 0).add (h.coord 1)).le_const
    · intro s hs _
      change -growth p (x s) * x s 1 + (growth p (x s) - p.loss) * x s 1 ≤ _
      linarith [mul_nonneg p.hloss.1 (phys s hs 1).1]
    · rw [h.start]
      linarith [hi.s.2, hi.biomass.2]
  have ht' : t ∈ horizon := ⟨ht.1, by linarith [ht.2]⟩
  have rate : ∀ s ∈ Ioo (0 : ℝ) t, -(13 / 1000) ≤ rhs p d (fixed v) s (x s) 0 := by
    intro s hs
    have hs' : s ∈ horizon := ⟨hs.1.le, hs.2.le.trans ht'.2⟩
    have hp := phys s hs'
    have hS := (hp 0).1
    have hX := (hp 1).1
    have pro : x s 0 * x s 1 ≤ 252 / 1000 := by
      nlinarith [sq_nonneg (x s 0 - x s 1),
        mul_self_le_mul_self (add_nonneg hS hX) (sum s hs')]
    have he := Real.rpow_nonneg (hp 2).1 p.power
    have hc := Real.rpow_pos_of_pos (by linarith [p.hscale.1] : 0 < p.scale) p.power
    have hG : growth p (x s) ≤ 51 / 1000 * x s 0 := by
      unfold growth
      have frac := div_nonneg
        (mul_nonneg (by linarith [p.hburden.1] : 0 ≤ p.burden) he)
        (add_nonneg hc.le he)
      exact (mul_le_of_le_one_right
        (mul_nonneg (by linarith [p.hrate.1] : 0 ≤ p.rate) hS)
        (sub_le_self _ frac)).trans (mul_le_mul_of_nonneg_right p.hrate.2 hS)
    change _ ≤ -growth p (x s) * x s 1
    linarith [mul_le_mul_of_nonneg_right hG hX]
  have w := (h.coord 0).gain start_mem ht' ht.1 rate
  rw [h.start] at w
  linarith [hi.s.1, ht.2]

private theorem growth_floor (hr : p.rate = 51 / 1000) (hc : p.burden = 19 / 100)
    (hn : p.power = 2) (hs : p.scale = 1) {z : State} (hp : Physical z)
    (hz : 846 / 1000 ≤ z 0) : 36 / 1000 ≤ growth p z := by
  have he : z 2 ≤ 2 := (hp 2).2
  have hsq := mul_self_le_mul_self (hp 2).1 he
  have coeff : 848 / 1000 ≤ 1 - 19 / 100 * z 2 ^ 2 / (1 + z 2 ^ 2) := by
    have b : 19 / 100 * z 2 ^ 2 / (1 + z 2 ^ 2) ≤ 152 / 1000 := by
      apply (div_le_iff₀ (by positivity : 0 < 1 + z 2 ^ 2)).mpr
      linarith
    linarith
  unfold growth
  rw [hr, hc, hn, hs, Real.rpow_two, Real.rpow_two, one_pow]
  linarith [mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 51 / 1000))
    coeff (by norm_num) (by linarith : 0 ≤ 51 / 1000 * z 0)]

private theorem removal_tangent (hk : p.k = 1 / 20) {m : ℝ} (hm : 0 ≤ m) :
    removal p (1881 / 2000) m ≤ 86 / 100 * m + 37 / 1000 := by
  unfold removal
  rw [hk]
  apply (div_le_iff₀ (by positivity : 0 < 1 + 1 / 20 * m)).mpr
  nlinarith [sq_nonneg (1720 * m - 1573)]

private theorem early_le {s t : ℝ} (ht : t ∈ Icc 0 4) (hs : s ∈ Ioo (0 : ℝ) t) :
    s ∈ Icc 0 4 := ⟨hs.1.le, hs.2.le.trans ht.2⟩

private theorem early_mem {t : ℝ} (ht : t ∈ Icc 0 4) : t ∈ horizon :=
  ⟨ht.1, by linarith [ht.2]⟩

private theorem early_enzyme (hd : p.decay = 202 / 25) (hi : Initial x₀)
    (hv : Schedule v) (hx : Run p d (fixed v) x₀ x)
    (phys : ∀ s ∈ horizon, Physical (x s))
    (grow : ∀ s ∈ Icc 0 4, 36 / 1000 ≤ growth p (x s)) :
    ∀ t ∈ Icc 0 4, x t 2 ≤ 1775 / 1000 := by
  intro t ht
  apply ceilingOn (hx.toIntegralSolution.coord 2) start_mem (early_mem ht) ht.1
  · rw [hx.toIntegralSolution.start]
    linarith [hi.e.2]
  intro s hs habove
  have hs' := early_le ht hs
  change v s - (p.decay + growth p (x s)) * x s 2 ≤ 0
  rw [hd]
  linarith [(hv.2 s (early_mem hs')).2,
    mul_le_mul_of_nonneg_right (grow s hs') (phys s (early_mem hs') 2).1]

private theorem unloaded_ceiling (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hi : Initial x₀) (hm : x₀ 3 = 3 / 5)
    (hv : Schedule v) (hx : Run p (load (1881 / 2000) 2 false) (fixed v) x₀ x)
    (phys : ∀ s ∈ horizon, Physical (x s))
    (grow : ∀ s ∈ Icc 0 4, 36 / 1000 ≤ growth p (x s)) :
    ∀ t ∈ Icc 0 4, x t 3 + decaying (108 / 100) (1046 / 1000) 0 t ≤ 168 / 100 := by
  have E := early_enzyme hd hi hv hx phys grow
  intro t ht
  apply decay_estimate (hx.toIntegralSolution.coord 3) start_mem (early_mem ht) ht.1
  · rw [hx.toIntegralSolution.start, hm]
    norm_num
  · norm_num
  intro s hs
  have hs' := early_le ht hs
  change p.a * x s 2 - (p.b + growth p (x s)) * x s 3 -
    removal p (load (1881 / 2000) 2 false s) (x s 3) ≤ _
  rw [ha, hb, show removal p (load (1881 / 2000) 2 false s) (x s 3) = 0 by simp [removal, load]]
  linarith [E s hs', mul_le_mul_of_nonneg_right (grow s hs') (phys s (early_mem hs') 3).1]

section HardInstance

variable (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 1 / 20) (hr : p.rate = 51 / 1000)
    (hc : p.burden = 19 / 100) (hn : p.power = 2) (hs : p.scale = 1)
    (hi : Initial x₀) (hm : x₀ 3 = 3 / 5) (hv : Schedule v)
    (hx : Run p (load (1881 / 2000) 2 false) (fixed v) x₀ x)
    (hy : Run p (load (1881 / 2000) 2 true) (fixed v) x₀ y)
include ha hb hd hk hr hc hn hs hi hm hv hx hy

/-- A time-dependent upper limit on the gap for a common schedule.
Before the step, the readings agree. From time two through time four
their difference is bounded by the two-exponential comparison curve. -/
theorem hard_gap_curve :
    ∀ t ∈ Icc (0 : ℝ) 4, x t 3 - y t 3 ≤ if t < 2 then 0 else errorEnvelope t := by
  have hd₀ := demand_load (by norm_num : (1881 / 2000 : ℝ) ∈ Icc (1881 / 2000) (101 / 100)) 2
  have px := hx.bounds (hd₀ false) hv.policy hi
  have py := hy.bounds (hd₀ true) hv.policy hi
  have eq := common_upstream p (hd₀ false) hv.policy
    hx.toIntegralSolution hy.toIntegralSolution px py
  have gx : ∀ s ∈ Icc 0 4, 36 / 1000 ≤ growth p (x s) :=
    fun s h => growth_floor hr hc hn hs (px s (early_mem h))
      (substrate_floor hi hx.toIntegralSolution px h)
  have gy : ∀ s ∈ Icc 0 4, 36 / 1000 ≤ growth p (y s) :=
    fun s h => growth_floor hr hc hn hs (py s (early_mem h))
      (substrate_floor hi hy.toIntegralSolution py h)
  have hxmax := unloaded_ceiling ha hb hd hi hm hv hx px gx
  let D := fun t => x t 3 + (-1) * y t 3
  let r := fun t => rhs p (load (1881 / 2000) 2 false) (fixed v) t (x t) 3 +
    (-1) * rhs p (load (1881 / 2000) 2 true) (fixed v) t (y t) 3
  have balance : Balance D r :=
    (hx.toIntegralSolution.coord 3).add ((hy.toIntegralSolution.coord 3).mul (-1))
  have gap : ∀ t ∈ horizon, r t =
      removal p (load (1881 / 2000) 2 true t) (y t 3) - (p.b + growth p (y t)) * D t := by
    intro t ht
    obtain ⟨hS, _, hE⟩ := eq t ht
    simpa [r, D, rhs, fixed, load, sub_eq_add_neg] using
      gap_identity p (load (1881 / 2000) 2 true t) (v t) (x t) (y t) hS hE
  have init : D 0 = 0 := by simp [D, hx.toIntegralSolution.start, hy.toIntegralSolution.start]
  have pre : ∀ s ∈ Icc (0 : ℝ) 2, D s ≤ 0 := by
    intro s h
    have h' : s ∈ horizon := ⟨h.1, by linarith [h.2]⟩
    apply ceilingOn balance start_mem h' h.1 init.le
    intro b hb' above
    have hmem : b ∈ horizon := ⟨hb'.1.le, hb'.2.le.trans h'.2⟩
    rw [gap b hmem, show removal p (load (1881 / 2000) 2 true b) (y b 3) = 0 by
      simp [removal, load, not_le.mpr (hb'.2.trans_le h.2)]]
    exact sub_nonpos.mpr (mul_nonneg (by linarith [(growth_bounds p (py b hmem)).1]) above.le)
  have positive : ∀ t ∈ horizon, 0 ≤ D t := by
    apply balance.nonneg _ init.ge
    intro s h below
    rw [gap s h]
    have hn' := (removal_bounds p ((hd₀ true).2 s h) (py s h 3).1).1
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (by linarith [(growth_bounds p (py s h)).1]) below.le).trans hn')
  intro t ht
  rw [show x t 3 - y t 3 = D t by unfold D; ring]
  by_cases ht₂' : t < 2
  · rw [ite_eq_left ht₂']
    exact pre t ⟨ht.1, ht₂'.le⟩
  rw [ite_eq_right ht₂']
  have ht₂ := le_of_not_gt ht₂'
  have h2 : (2 : ℝ) ∈ horizon := by norm_num [horizon]
  have hZ := balance.add (decaying_balance (108 / 100) (1046 / 1000) 0)
  have bound : D t + decaying (108 / 100) (1046 / 1000) 0 t +
      decaying (7775 / 10000 - decaying (108 / 100) (1046 / 1000) 0 2)
        (1906 / 1000) 2 t ≤ 7775 / 10000 := by
    apply decay_estimate hZ h2 (early_mem ht) ht₂
    · linarith [pre 2 (by norm_num)]
    · norm_num
    intro s hs'
    have h : s ∈ Icc (0 : ℝ) 4 := ⟨by linarith [hs'.1], hs'.2.le.trans ht.2⟩
    rw [gap s (early_mem h), hb, show load (1881 / 2000) 2 true s = 1881 / 2000 by
      simp [load, hs'.1.le]]
    have lower := mul_le_mul_of_nonneg_right (gy s h) (positive s (early_mem h))
    have rem := removal_tangent hk (py s (early_mem h) 3).1
    have ident : x s 3 = D s + y s 3 := by unfold D; ring
    linarith [hxmax s h]
  simp only [decaying, sub_zero] at bound
  unfold errorEnvelope
  linarith

/-- A deadline of three leaves a strict necessary noise radius below 0.3185. -/
theorem hard_gap_upper_three : ∀ t ∈ Icc (0 : ℝ) 3, x t 3 - y t 3 ≤ 637 / 1000 := by
  intro t ht
  apply (hard_gap_curve ha hb hd hk hr hc hn hs hi hm hv hx hy t
    ⟨ht.1, by linarith [ht.2]⟩).trans
  split
  · norm_num
  · exact errorEnvelope_three ht.2

/-- A deadline of four leaves a strict necessary noise radius below 0.374. -/
theorem hard_gap_upper_four : ∀ t ∈ Icc (0 : ℝ) 4, x t 3 - y t 3 ≤ 748 / 1000 := by
  intro t ht
  apply (hard_gap_curve ha hb hd hk hr hc hn hs hi hm hv hx hy t ht).trans
  split
  · norm_num
  · exact errorEnvelope_four ht.2

/-- In particular, even a gap of three quarters is too large for this plant. -/
theorem hard_gap_upper : ∀ t ∈ Icc (0 : ℝ) 4, x t 3 - y t 3 ≤ 3 / 4 := by
  intro t ht
  exact (hard_gap_upper_four ha hb hd hk hr hc hn hs hi hm hv hx hy t ht).trans (by norm_num)

end HardInstance


set_option maxRecDepth 4096 in
/-- The unloaded history cannot fall faster than exponential decay.
The loaded history has a finite maximum recovery rate. These two
bounds apply even to different schedules, after the sample has been read. -/
private theorem deadline_gap {w : ℝ → ℝ} {z : ℝ → State}
    (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 1 / 20) (hr : p.rate = 51 / 1000)
    (hc : p.burden = 19 / 100) (hn : p.power = 2) (hs : p.scale = 1)
    (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (1881 / 2000) 2 false) (fixed v) x₀ x)
    (hw : Schedule w) (hz : Run p (load (1881 / 2000) 2 true) (fixed w) x₀ z)
    {t b H U V : ℝ} (ht : t ∈ Icc 2 b) (hb₄ : b ≤ 4) (hH : b - t ≤ H)
    (hH' : H ≤ 1) (hU : 0 ≤ U) (hV : V ≤ 946 / 1000)
    (h1 : 6 / 5 < U * (1 + (-1062 / 1000 * H) / 256) ^ 256)
    (h2 : 146 / 1000 < (946 / 1000 - V) * (1 + (-186 / 100 * H) / 256) ^ 256)
    (hxu : x b 3 ≤ 6 / 5) (hzl : 4 / 5 ≤ z b 3) : x t 3 - z t 3 ≤ U - V := by
  have hd₀ := demand_load (by norm_num : (1881 / 2000 : ℝ) ∈ Icc (1881 / 2000) (101 / 100)) 2
  have px := hx.bounds (hd₀ false) hv.policy hi
  have pz := hz.bounds (hd₀ true) hw.policy hi
  have gz : ∀ s ∈ Icc 0 4, 36 / 1000 ≤ growth p (z s) :=
    fun s h => growth_floor hr hc hn hs (pz s (early_mem h))
      (substrate_floor hi hz.toIntegralSolution pz h)
  have he := early_enzyme hd hi hw hz pz gz
  have htm : t ∈ horizon := ⟨by linarith only [ht.1], by linarith only [ht.2, hb₄]⟩
  have hbm : b ∈ horizon := ⟨by linarith only [ht.1, ht.2], by linarith only [hb₄]⟩
  have upper : -1 * x b 3 + decaying (x t 3) (1062 / 1000) t b ≤ 0 := by
    apply decay_estimate ((hx.toIntegralSolution.coord 3).mul (-1)) htm hbm ht.2
    · linarith only
    · norm_num
    intro s h
    have m : s ∈ horizon := ⟨htm.1.trans h.1.le, h.2.le.trans hbm.2⟩
    change -1 * (p.a * x s 2 - (p.b + growth p (x s)) * x s 3 -
      removal p (load (1881 / 2000) 2 false s) (x s 3)) ≤ _
    rw [ha, hb, show removal p (load (1881 / 2000) 2 false s) (x s 3) = 0 by simp [removal, load]]
    linarith only [(px s m 2).1,
      mul_le_mul_of_nonneg_right (growth_bounds p (px s m)).2 (px s m 3).1]
  have lower : z b 3 + decaying (946 / 1000 - z t 3) (186 / 100) t b ≤ 946 / 1000 := by
    apply decay_estimate (hz.toIntegralSolution.coord 3) htm hbm ht.2
    · linarith only
    · norm_num
    intro s h
    have m : s ∈ Icc (0 : ℝ) 4 := ⟨htm.1.trans h.1.le, h.2.le.trans hb₄⟩
    have h₀ := (pz s (early_mem m) 3).1
    have h₃ : z s 3 ≤ 3 := (pz s (early_mem m) 3).2
    have rem : 814 / 1000 * z s 3 ≤ removal p (load (1881 / 2000) 2 true s) (z s 3) := by
      unfold removal
      rw [hk, show load (1881 / 2000) 2 true s = 1881 / 2000 by simp [load, ht.1.trans h.1.le]]
      apply (le_div_iff₀ (by positivity : 0 < 1 + 1 / 20 * z s 3)).mpr
      linarith only [h₀, mul_le_mul_of_nonneg_right h₃ h₀]
    change p.a * z s 2 - (p.b + growth p (z s)) * z s 3 -
      removal p (load (1881 / 2000) 2 true s) (z s 3) ≤ _
    rw [ha, hb]
    linarith only [rem, he s m, mul_le_mul_of_nonneg_right (gz s m) h₀]
  unfold decaying at lower upper
  apply sub_le_sub
  · by_contra! h
    have e := (exp_floor (-1062 / 1000 * H) (by linarith only [hH'])).trans
      (Real.exp_le_exp.mpr (by linarith only [hH] : -1062 / 1000 * H ≤ -(1062 / 1000) * (b - t)))
    have big := h1.trans_le (mul_le_mul h.le e (by positivity) (hU.trans h.le))
    linarith only [upper, hxu, big]
  · by_contra! h
    have e := (exp_floor (-186 / 100 * H) (by linarith only [hH'])).trans
      (Real.exp_le_exp.mpr (by linarith only [hH] : -186 / 100 * H ≤ -(186 / 100) * (b - t)))
    have big := h2.trans_le (mul_le_mul (sub_le_sub_left h.le (946 / 1000)) e (by positivity)
      (by linarith only [h, hV] : 0 ≤ 946 / 1000 - z t 3))
    linarith only [lower, hzl, big]

section Track

variable {w : ℝ → ℝ} {z : ℝ → State} {t : ℝ}
    (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 1 / 20) (hr : p.rate = 51 / 1000)
    (hc : p.burden = 19 / 100) (hn : p.power = 2) (hs : p.scale = 1)
    (hi : Initial x₀) (hm : x₀ 3 = 3 / 5) (hv : Schedule v)
    (hx : Run p (load (1881 / 2000) 2 false) (fixed v) x₀ x)
    (hy : Run p (load (1881 / 2000) 2 true) (fixed v) x₀ y)
    (hw : Schedule w) (hz : Run p (load (1881 / 2000) 2 true) (fixed w) x₀ z)
    (agree : z t 3 = y t 3)
include ha hb hd hk hr hc hn hs hi hm hv hx hy hw hz agree

/-- At time 4, suppose the unloaded continuation stays below the upper
limit and the loaded continuation clears the lower limit. Only the sampled
value of the loaded trajectory needs to agree with its common-input run.
Until 3.81 use the forward envelope. Afterwards use the deadline bounds. -/
theorem hard_gap_track_four (ht : t ∈ Icc 0 4)
    (hxu : x 4 3 ≤ 6 / 5) (hzl : 4 / 5 ≤ z 4 3) :
    x t 3 - y t 3 ≤ 739 / 1000 := by
  by_cases early : t ≤ 381 / 100
  · apply (hard_gap_curve ha hb hd hk hr hc hn hs hi hm hv hx hy t ht).trans
    split
    · norm_num
    apply (errorEnvelope_bound early (by norm_num)).trans
    norm_num
  have bound := deadline_gap ha hb hd hk hr hc hn hs hi hv hx hw hz
    (H := 19 / 100) (U := 1469 / 1000) (V := 737 / 1000)
    ⟨by linarith, ht.2⟩ (by norm_num) (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxu hzl
  rw [agree] at bound
  linarith

/-- The analogous limit for a tracking requirement beginning at time 3.
Here the two estimates meet near 2.878. -/
theorem hard_gap_track_three (ht : t ∈ Icc 0 3)
    (hxu : x 3 3 ≤ 6 / 5) (hzl : 4 / 5 ≤ z 3 3) :
    x t 3 - y t 3 ≤ 606 / 1000 := by
  by_cases early : t ≤ 2878 / 1000
  · apply (hard_gap_curve ha hb hd hk hr hc hn hs hi hm hv hx hy t
      ⟨ht.1, by linarith [ht.2]⟩).trans
    split
    · norm_num
    apply (errorEnvelope_bound early (by norm_num)).trans
    norm_num
  have bound := deadline_gap ha hb hd hk hr hc hn hs hi hv hx hw hz
    (H := 122 / 1000) (U := 1367 / 1000) (V := 762 / 1000)
    ⟨by linarith, ht.2⟩ (by norm_num) (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxu hzl
  rw [agree] at bound
  linarith

end Track
end
end OneBitLimits
