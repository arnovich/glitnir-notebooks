import OneBitLimits.Parabola
import OneBitLimits.Prefix
import OneBitLimits.Window

/-! # The enzyme already present when the observation is made

If the shared enzyme level is high, even stopping production altogether
leaves residual input in the unloaded history. If low, even maximal
production leaves a transient deficit in the loaded history.
-/

namespace OneBitLimits
open MissingBit Set

/-- Compare a metabolite with a decaying contribution from the enzyme
level at the beginning of the interval. Use the same inequality for
the negative loaded metabolite and the enzyme shortfall. -/
theorem retained_input {f r e q : ℝ → ℝ} {S T b k L : ℝ}
    (m : Balance f r) (enzyme : Balance e q)
    (hs : S ∈ horizon) (ht : T ∈ horizon) (hst : S ≤ T)
    (hb : 0 < b) (hk : 0 < k)
    (rate : ∀ s ∈ Ioo S T, b * (L - f s) + 99 / 100 * e s ≤ r s)
    (decay : ∀ s ∈ Ioo S T, -(b + k) * e s ≤ q s) :
    k * f S ≤ k * L + k * (f T - L) * Real.exp (b * (T - S)) -
      99 / 100 * e S * (1 - Real.exp (-(k * (T - S)))) := by
  let G (t : ℝ) := e S * Real.exp (-(b + k) * (t - S))
  have gc : Continuous G := by unfold G; fun_prop
  have gc' : Continuous (fun t => -(b + k) * G t) := continuous_const.mul gc
  have bg : Balance G (fun t => -(b + k) * G t) := by
    refine ⟨gc.continuousOn, gc'.intervalIntegrable _ _, ?_⟩
    intro a _ u _
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (gc'.intervalIntegrable _ _)
    intro x _
    unfold G
    convert (((((hasDerivAt_id' x).sub_const S).const_mul (-(b + k))).exp).const_mul
      (e S)) using 1
    ring
  have lower : ∀ t ∈ Ioo S T, G t ≤ e t := by
    intro t h
    have hh : t ∈ horizon := ⟨hs.1.trans h.1.le, h.2.le.trans ht.2⟩
    have cmp := gap_exp_compare (A := 0) (B := b + k) enzyme hs hh h.1.le
      (by linarith) (by
        intro u hu
        linarith [decay u ⟨hu.1, hu.2.trans h.2⟩])
    unfold G
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    apply le_of_mul_le_mul_left _ (add_pos hb hk)
    linarith only [cmp]
  have cmb := gap_exp_compare (A := b * k * L) (B := b)
    ((m.mul k).add (bg.mul (99 / 100))) hs ht hst hb.le (by
      intro t h
      have hmul := mul_le_mul_of_nonneg_left (rate t h) hk.le
      linarith only [hmul, mul_le_mul_of_nonneg_left (lower t h) hk.le])
  have base : G S = e S := by simp [G]
  have final : G T * Real.exp (b * (T - S)) = e S * Real.exp (-(k * (T - S))) := by
    unfold G
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [base] at cmb
  apply le_of_mul_le_mul_left _ hb
  linarith only [cmb, congrArg (b * ·) final]

/-- Two elementary rational estimates of the exponential. -/
private theorem hundredth (s : ℝ) (hs : 0 ≤ s / 100 + 1) :
    (s / 100 + 1)^100 ≤ Real.exp s := by
  calc
    _ ≤ Real.exp (s / 100)^100 := pow_le_pow_left₀ hs (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring

private theorem exp_top {s u : ℝ} (h : 0 ≤ -s / 100 + 1)
    (hu : 0 ≤ u) (check : 1 ≤ u * (-s / 100 + 1)^100) : Real.exp s ≤ u := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-s))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact check.trans (mul_le_mul_of_nonneg_left (hundredth (-s) h) hu)

private theorem backward {f r e q : ℝ → ℝ} {S T b k L C R J : ℝ}
    (m : Balance f r) (enzyme : Balance e q)
    (hs : S ∈ horizon) (ht : T ∈ horizon) (hst : S ≤ T)
    (hb : 0 < b) (hk : 0 < k)
    (rate : ∀ s ∈ Ioo S T, b * (L - f s) + 99 / 100 * e s ≤ r s)
    (decay : ∀ s ∈ Ioo S T, -(b + k) * e s ≤ q s)
    (last : f T ≤ R) (hr : L ≤ R) (he : 0 ≤ e S)
    (growth : Real.exp (b * (T - S)) ≤ C)
    (lag : Real.exp (-(k * (T - S))) ≤ 1 - k * J) :
    f S ≤ L + (R - L) * C - 99 / 100 * J * e S := by
  have cmp := retained_input m enzyme hs ht hst hb hk rate decay
  have top := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show f T - L ≤ R - L by linarith) (Real.exp_pos (b * (T - S))).le) hk.le
  have top' := mul_le_mul_of_nonneg_left growth (mul_nonneg hk.le (sub_nonneg.mpr hr))
  apply le_of_mul_le_mul_left _ hk
  linarith only [cmp, top, top', mul_le_mul_of_nonneg_left lag he]

variable {p : Plant} {x₀ : State} {v w : ℝ → ℝ} {x y : ℝ → State}

private theorem back_unloaded (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (h0 : x 4 3 ≤ 6 / 5) :
    x (197 / 50) 3 ≤ 0 + (6 / 5 - 0) * (106585 / 100000) -
      99 / 100 * (488 / 10000) * x (197 / 50) 2 := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have px := hx.bounds hd0 hv.policy hi
  refine backward (b := 531 / 500) (k := 707 / 100)
    (hx.toIntegralSolution.coord 3) (hx.toIntegralSolution.coord 2)
    (by norm_num [horizon]) (by norm_num [horizon]) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ h0 (by norm_num)
    (px _ (by norm_num [horizon]) 2).1 ?_ ?_
  · intro s hs
    have mem : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    change _ ≤ p.a * x s 2 - (p.b + growth p (x s)) * x s 3 - removal p 0 (x s 3)
    simp only [ha, hb, removal, zero_mul, zero_div, sub_zero]
    linarith [mul_le_mul_of_nonneg_right (growth_bounds p (px s mem)).2 (px s mem 3).1]
  · intro s hs
    have mem : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    change _ ≤ v s - (p.decay + growth p (x s)) * x s 2
    rw [hd]
    linarith [(hv.2 s mem).1,
      mul_le_mul_of_nonneg_right (growth_bounds p (px s mem)).2 (px s mem 2).1]
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num

private theorem back_loaded (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hw : Schedule w)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (h1 : 4 / 5 ≤ y 4 3) :
    -1 * y (197 / 50) 3 ≤ -(874 / 1000) + (-(4 / 5) - -(874 / 1000)) * (1129 / 1000) -
      99 / 100 * (488 / 10000) * (1783 / 1000 + -1 * y (197 / 50) 2) := by
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have py := hy.bounds hd1 hw.policy hi
  have constant : Balance (fun _ => 1783 / 1000) (fun _ => 0) := by
    refine ⟨continuousOn_const, intervalIntegrable_const, ?_⟩
    intro s _ t _
    simp
  refine backward (b := 202 / 100) (k := 606 / 100)
    ((hy.toIntegralSolution.coord 3).mul (-1)) (constant.add ((hy.toIntegralSolution.coord 2).mul (-1)))
    (by norm_num [horizon]) (T := 4) (by norm_num [horizon]) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ (by linarith) (by norm_num)
    (by linarith [enzyme_ceiling hd hi hw hd1 hy (197 / 50) (by norm_num [horizon])]) ?_ ?_
  · intro s hs
    have mem : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have active : load (101 / 100) 1 true s = 101 / 100 := by
      simp [load, show 1 ≤ s by linarith [hs.1]]
    change _ ≤ -1 * (p.a * y s 2 - (p.b + growth p (y s)) * y s 3 -
      removal p (load (101 / 100) 1 true s) (y s 3))
    simp only [ha, hb, active, removal, hk, zero_mul, add_zero, div_one]
    linarith [mul_nonneg (growth_bounds p (py s mem)).1 (py s mem 3).1]
  · intro s hs
    have mem : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    change _ ≤ 0 + -1 * (w s - (p.decay + growth p (y s)) * y s 2)
    rw [hd]
    linarith [(hw.2 s mem).2, mul_nonneg (growth_bounds p (py s mem)).1 (py s mem 2).1]
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num

/-- For this admissible plant and every allowed initial state it is too
late to disclose the bit at 3.94, even for the single target at time 4. -/
theorem sharp_deadline (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hv : Schedule v) (hw : Schedule w)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (same : EqOn v w (Ico 0 (197 / 50)))
    (h0 : x 4 3 ≤ 6 / 5) (h1 : 4 / 5 ≤ y 4 3) : False := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have hT : (197 / 50 : ℝ) ∈ horizon := by norm_num [horizon]
  obtain ⟨z, hz, _⟩ := well_posed p hd1 hv.policy hi
  have eq : z (197 / 50) = y (197 / 50) := prefix_eq hi hd1 hd1 hv hw hz hy hT
    (fun _ _ => rfl) same (right_mem_Icc.mpr hT.1)
  have he := (common_upstream p hd0 hv.policy hx.toIntegralSolution hz.toIntegralSolution
    (hx.bounds hd0 hv.policy hi) (hz.bounds hd1 hv.policy hi) _ hT).2.2
  have gap := parabola ha hb hd hk hi hv hx hz (197 / 50) (by norm_num)
  rw [eq] at he gap
  have u := back_unloaded ha hb hd hi hv hx h0
  have z' := back_loaded ha hb hd hk hi hw hy h1
  have cap := enzyme_ceiling hd hi hw hd1 hy _ hT
  rw [he] at u
  linarith only [u, z', gap, cap, sq_nonneg (x (197 / 50) 3 - 1193 / 1000)]

private theorem cubic_rate {u z e g : ℝ} (hu : 0 ≤ u) (he : e ≤ 1775 / 1000)
    (hg : 36 / 1000 ≤ g) (hw : 0 < 5747 / 20000 * u ^ 2 + 39 / 20000 * u ^ 3 - (u - z)) :
    5747 / 20000 * (2 * u * (99 / 100 * e - (101 / 100 + g) * u)) +
      39 / 20000 * (3 * u ^ 2 * (99 / 100 * e - (101 / 100 + g) * u)) -
      ((99 / 100 * e - (101 / 100 + g) * u) -
      (99 / 100 * e - (101 / 100 + g) * z - 101 / 100 * z)) <
      -(205 / 100) * (5747 / 20000 * u ^ 2 + 39 / 20000 * u ^ 3 - (u - z)) := by
  have production := mul_nonpos_of_nonneg_of_nonpos hu
    (by linarith : 2 * (5747 / 20000) * (99 / 100 * e) - 101 / 100 ≤ 0)
  have second := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u)
    (by linarith : 3 * (39 / 20000) * (99 / 100 * e) - 5747 / 20000 * g ≤ 0)
  have third := mul_nonneg (by linarith : 0 ≤ 101 / 100 + 2 * g) (pow_nonneg hu 3)
  linarith only [production, second, third, hw,
    mul_nonneg (by linarith : 0 ≤ g - 36 / 1000) hw.le]

private theorem cubic_decay (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hk : p.k = 0)
    (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed v) x₀ y)
    (grow : ∀ t ∈ Icc (0 : ℝ) 4, 36 / 1000 ≤ growth p (x t))
    (enz : ∀ t ∈ Icc (0 : ℝ) 4, x t 2 ≤ 1775 / 1000)
    {A : ℝ} (hA : 0 < A)
    (hbase : 5747 / 20000 * (x (101 / 100) 3) ^ 2 + 39 / 20000 * (x (101 / 100) 3) ^ 3 ≤ A) :
    ∀ t ∈ Icc (101 / 100 : ℝ) 4,
      5747 / 20000 * (x t 3) ^ 2 + 39 / 20000 * (x t 3) ^ 3 - (x t 3 - y t 3) ≤ A * Real.exp (-(205 / 100) * (t - 101 / 100)) := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have px := hx.bounds hd0 hv.policy hi
  have py := hy.bounds hd1 hv.policy hi
  have up := common_upstream p hd0 hv.policy hx.toIntegralSolution hy.toIntegralSolution px py
  let u := fun t => x t 3
  let z := fun t => y t 3
  let w := fun t => 5747 / 20000 * u t ^ 2 + 39 / 20000 * u t ^ 3 - (u t - z t)
  let r := fun t => rhs p (load (101 / 100) 1 false) (fixed v) t (x t) 3
  let q := fun t => rhs p (load (101 / 100) 1 true) (fixed v) t (y t) 3
  let w' := fun t => 5747 / 20000 * (2 * u t * r t) + 39 / 20000 * (3 * u t ^ 2 * r t) - (r t - q t)
  let B := fun t : ℝ => A * Real.exp (-(205 / 100) * (t - 101 / 100))
  have hw : ContinuousOn w (Icc (101 / 100) 4) := by
    have sub : Icc (101 / 100 : ℝ) 4 ⊆ horizon := Icc_subset_Icc (by norm_num) (by norm_num)
    have cu := (hx.toIntegralSolution.coord 3).cont.mono sub
    have cz := (hy.toIntegralSolution.coord 3).cont.mono sub
    exact ((continuousOn_const.mul (cu.pow 2)).add (continuousOn_const.mul (cu.pow 3))).sub (cu.sub cz)
  have hw' : ∀ t ∈ Ico (101 / 100 : ℝ) 4, HasDerivWithinAt w (w' t) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Ioo (1 : ℝ) 25 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have du := step_metabolite_deriv hx t ht'
    have dz := step_metabolite_deriv hy t ht'
    have dw := (((du.fun_pow 2).const_mul (5747 / 20000)).fun_add ((du.fun_pow 3).const_mul (39 / 20000))).sub (du.sub dz)
    norm_num at dw
    exact dw.hasDerivWithinAt
  have base : w (101 / 100) ≤ B (101 / 100) := by
    have hgap := ordered hi hv hx hy (101 / 100) (by norm_num [horizon])
    simp [B, w, u, z]
    linarith
  have dB : ∀ t : ℝ, HasDerivAt B (-(205 / 100) * B t) t := by
    intro t
    have h := ((((hasDerivAt_id' t).sub_const (101 / 100)).const_mul (-(205 / 100))).exp).const_mul A
    convert h using 1
    unfold B
    ring
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary hw hw' base dB ?_ ht
  intro s hs hwB
  have hs' : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : 1 ≤ s := by linarith [hs.1]
  have hwpos : 0 < w s := hwB.symm ▸ mul_pos hA (Real.exp_pos _)
  obtain ⟨hs0, _, hs2⟩ := up s hs'
  have hg : growth p (y s) = growth p (x s) := by unfold growth; rw [hs0, hs2]
  rw [← hwB]
  have hr : r s = 99 / 100 * x s 2 - (101 / 100 + growth p (x s)) * x s 3 := by
    change p.a * x s 2 - (p.b + growth p (x s)) * x s 3 - removal p 0 (x s 3) = _
    simp [ha, hb, removal]
  have hq : q s = 99 / 100 * x s 2 - (101 / 100 + growth p (x s)) * y s 3 -
      101 / 100 * y s 3 := by
    change p.a * y s 2 - (p.b + growth p (y s)) * y s 3 -
      removal p (load (101 / 100) 1 true s) (y s 3) = _
    rw [hg, ← hs2, ha, hb]
    simp [removal, hk, load, h1]
  unfold w'
  rw [hr, hq]
  exact cubic_rate (px s hs' 3).1 (enz s ⟨hs'.1, hs.2.le⟩)
    (grow s ⟨hs'.1, hs.2.le⟩) hwpos

private theorem before_four {t : ℝ} (h : t ∈ Icc (0 : ℝ) 4) : t ∈ horizon :=
  ⟨h.1, by linarith [h.2]⟩

private theorem growth_box {d : ℝ → ℝ} (hr : p.rate = 51 / 1000)
    (hc : p.burden = 19 / 100) (hn : p.power = 2) (hs : p.scale = 1)
    (hi : Initial x₀) (hv : Schedule v) (hd : Demand d) (hx : Run p d (fixed v) x₀ x) :
    ∀ t ∈ Icc (0 : ℝ) 4, growth p (x t) ∈ Icc (36 / 1000) (46 / 1000) := by
  have phys := hx.bounds hd hv.policy hi
  have h := hx.toIntegralSolution
  have sum : ∀ s ∈ horizon, x s 0 + x s 1 ≤ 1002 / 1000 := by
    apply ((h.coord 0).add (h.coord 1)).le_const
    · intro s h' _
      change -growth p (x s) * x s 1 + (growth p (x s) - p.loss) * x s 1 ≤ _
      linarith [mul_nonneg p.hloss.1 (phys s h' 1).1]
    · rw [h.start]
      linarith [hi.s.2, hi.biomass.2]
  have upper (s : ℝ) (h' : s ∈ horizon) : growth p (x s) ≤ 51 / 1000 * x s 0 := by
    unfold growth
    rw [hr, hc, hn, hs, Real.rpow_two, Real.rpow_two, one_pow]
    have hn0 := (phys s h' 0).1
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  intro t ht
  have mem := before_four ht
  have bounds : x t 0 ∈ Icc (846 / 1000) (901 / 1000) := by
    constructor
    · have hrate := (h.coord 0).gain (δ := -(13 / 1000)) start_mem mem ht.1 (by
        intro s hs'
        have s' : s ∈ horizon := ⟨hs'.1.le, hs'.2.le.trans mem.2⟩
        have hprod := mul_self_le_mul_self
          (add_nonneg (phys s s' 0).1 (phys s s' 1).1) (sum s s')
        change _ ≤ -growth p (x s) * x s 1
        linarith only [hprod, sq_nonneg (x s 0 - x s 1),
          mul_le_mul_of_nonneg_right (upper s s') (phys s s' 1).1])
      rw [h.start] at hrate
      linarith [hi.s.1, ht.2]
    · apply (h.coord 0).le_const _ _ t mem
      · intro s hs' _
        change -growth p (x s) * x s 1 ≤ 0
        linarith [mul_nonneg (growth_bounds p (phys s hs')).1 (phys s hs' 1).1]
      · rw [h.start]; exact hi.s.2
  refine ⟨?_, by linarith [upper t mem, bounds.2]⟩
  have he : x t 2 ≤ 2 := (phys t mem 2).2
  have hsq := mul_self_le_mul_self (phys t mem 2).1 he
  have coeff : 848 / 1000 ≤ 1 - 19 / 100 * x t 2 ^ 2 / (1 + x t 2 ^ 2) := by
    have B : 19 / 100 * x t 2 ^ 2 / (1 + x t 2 ^ 2) ≤ 152 / 1000 := by
      apply (div_le_iff₀ (by positivity : 0 < 1 + x t 2 ^ 2)).mpr
      linarith
    linarith
  unfold growth
  rw [hr, hc, hn, hs, Real.rpow_two, Real.rpow_two, one_pow]
  linarith [mul_le_mul_of_nonneg_left coeff (by linarith [bounds.1] : 0 ≤ 51 / 1000 * x t 0),
    bounds.1]

private theorem enzyme_four {d : ℝ → ℝ} (hd : p.decay = 202 / 25) (hi : Initial x₀)
    (hv : Schedule v) (hdem : Demand d) (hx : Run p d (fixed v) x₀ x)
    (grow : ∀ t ∈ Icc (0 : ℝ) 4, growth p (x t) ∈ Icc (36 / 1000) (46 / 1000)) :
    ∀ t ∈ Icc (0 : ℝ) 4, x t 2 ≤ 1775 / 1000 := by
  intro t ht
  have comp := gap_exp_compare (A := -(72 / 5)) (B := 8116 / 1000)
    ((hx.toIntegralSolution.coord 2).mul (-1)) start_mem (before_four ht) ht.1 (by norm_num) (by
      intro s hs
      have mem : s ∈ Icc (0 : ℝ) 4 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      change _ ≤ -1 * (v s - (p.decay + growth p (x s)) * x s 2)
      rw [hd]
      linarith [(hv.2 s (before_four mem)).2, mul_le_mul_of_nonneg_right
        (grow s mem).1 (hx.bounds hdem hv.policy hi s (before_four mem) 2).1])
  rw [hx.toIntegralSolution.start] at comp
  by_contra! h
  have h' : 0 < -(72 / 5 : ℝ) - 8116 / 1000 * (-1 * x t 2) := by linarith
  linarith [mul_pos h' (Real.exp_pos (8116 / 1000 * (t - 0))), hi.e.2]

private theorem tight_unloaded (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (grow : ∀ t ∈ Icc (0 : ℝ) 4, growth p (x t) ∈ Icc (36 / 1000) (46 / 1000))
    {S T C J : ℝ} (hS : 1 ≤ S) (hST : S ≤ T) (hT : T ≤ 4)
    (hGrowth : Real.exp (1056 / 1000 * (T - S)) ≤ C)
    (lag : Real.exp (-(707 / 100 * (T - S))) ≤ 1 - 707 / 100 * J)
    (h0 : x T 3 ≤ 6 / 5) :
    x S 3 ≤ 0 + (6 / 5 - 0) * C -
      99 / 100 * J * x S 2 := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have px := hx.bounds hd0 hv.policy hi
  have si : S ∈ Icc (0 : ℝ) 4 := ⟨by linarith, hST.trans hT⟩
  have ti : T ∈ Icc (0 : ℝ) 4 := ⟨by linarith, hT⟩
  refine backward (b := 1056 / 1000) (k := 707 / 100)
    (hx.toIntegralSolution.coord 3) (hx.toIntegralSolution.coord 2)
    (before_four si) (before_four ti) hST
    (by norm_num) (by norm_num) ?_ ?_ h0 (by norm_num)
    (px _ (before_four si) 2).1 hGrowth lag
  · intro s hs
    have mem : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    change _ ≤ p.a * x s 2 - (p.b + growth p (x s)) * x s 3 - removal p 0 (x s 3)
    simp only [ha, hb, removal, zero_mul, zero_div, sub_zero]
    linarith [mul_le_mul_of_nonneg_right (grow s ⟨mem.1, hs.2.le.trans hT⟩).2 (px s mem 3).1]
  · intro s hs
    have mem : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    change _ ≤ v s - (p.decay + growth p (x s)) * x s 2
    rw [hd]
    linarith [(hv.2 s mem).1,
      mul_le_mul_of_nonneg_right (grow s ⟨mem.1, hs.2.le.trans hT⟩).2 (px s mem 2).1]

private theorem tight_loaded (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hw : Schedule w)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (grow : ∀ t ∈ Icc (0 : ℝ) 4, growth p (y t) ∈ Icc (36 / 1000) (46 / 1000))
    {S T C J : ℝ} (hS : 1 ≤ S) (hST : S ≤ T) (hT : T ≤ 4)
    (hGrowth : Real.exp (2056 / 1000 * (T - S)) ≤ C)
    (lag : Real.exp (-(606 / 100 * (T - S))) ≤ 1 - 606 / 100 * J)
    (h1 : 4 / 5 ≤ y T 3) :
    -1 * y S 3 ≤ -(8547 / 10000) + (-(4 / 5) - -(8547 / 10000)) * C -
      99 / 100 * J * (1775 / 1000 + -1 * y S 2) := by
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have py := hy.bounds hd1 hw.policy hi
  have constant : Balance (fun _ => 1775 / 1000) (fun _ => 0) := by
    refine ⟨continuousOn_const, intervalIntegrable_const, ?_⟩
    intro s _ t _
    simp
  have si : S ∈ Icc (0 : ℝ) 4 := ⟨by linarith, hST.trans hT⟩
  have ti : T ∈ Icc (0 : ℝ) 4 := ⟨by linarith, hT⟩
  refine backward (b := 2056 / 1000) (k := 606 / 100)
    ((hy.toIntegralSolution.coord 3).mul (-1)) (constant.add ((hy.toIntegralSolution.coord 2).mul (-1)))
    (before_four si) (before_four ti) hST
    (by norm_num) (by norm_num) ?_ ?_ (by linarith) (by norm_num)
    (by linarith [enzyme_four hd hi hw hd1 hy grow S si]) hGrowth lag
  · intro s hs
    have mem : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have active : load (101 / 100) 1 true s = 101 / 100 := by
      simp [load, show 1 ≤ s by linarith [hs.1]]
    change _ ≤ -1 * (p.a * y s 2 - (p.b + growth p (y s)) * y s 3 -
      removal p (load (101 / 100) 1 true s) (y s 3))
    simp only [ha, hb, active, removal, hk, zero_mul, add_zero, div_one]
    linarith [mul_le_mul_of_nonneg_right (grow s ⟨mem.1, hs.2.le.trans hT⟩).1 (py s mem 3).1]
  · intro s hs
    have mem : s ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    change _ ≤ 0 + -1 * (w s - (p.decay + growth p (y s)) * y s 2)
    rw [hd]
    linarith [(hw.2 s mem).2, mul_le_mul_of_nonneg_right (grow s ⟨mem.1, hs.2.le.trans hT⟩).1 (py s mem 2).1]

private theorem cubic_obstruction (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hr : p.rate = 51 / 1000) (hc : p.burden = 19 / 100)
    (hn : p.power = 2) (hs : p.scale = 1)
    (hi : Initial x₀) (hlow : x₀ 3 = 3 / 5)
    (hv : Schedule v) (hw : Schedule w)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    {S T C D J Z : ℝ} (same : EqOn v w (Ico 0 S))
    (hS : 101 / 100 ≤ S) (hST : S ≤ T) (hT4 : T ≤ 4)
    (g₀ : Real.exp (1056 / 1000 * (T - S)) ≤ C)
    (j₀ : Real.exp (-(707 / 100 * (T - S))) ≤ 1 - 707 / 100 * J)
    (g₁ : Real.exp (2056 / 1000 * (T - S)) ≤ D)
    (j₁ : Real.exp (-(606 / 100 * (T - S))) ≤ 1 - 606 / 100 * J)
    (ex : Real.exp (-(205 / 100) * (S - 101 / 100)) ≤ Z)
    (numerical : ∀ u z F : ℝ, 0 ≤ u → F ≤ 1775 / 1000 →
      u ≤ (6 / 5) * C - 99 / 100 * J * F →
      -z ≤ -(8547 / 10000) + (-(4 / 5) - -(8547 / 10000)) * D -
        99 / 100 * J * (1775 / 1000 - F) →
      5747 / 20000 * u^2 + 39 / 20000 * u^3 - (u - z) ≤ 53 / 100 * Z → False)
    (h0 : x T 3 ≤ 6 / 5) (h1 : 4 / 5 ≤ y T 3) : False := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have si : S ∈ Icc (0 : ℝ) 4 := ⟨by linarith, hST.trans hT4⟩
  have hT := before_four si
  obtain ⟨z, hz, _⟩ := well_posed p hd1 hv.policy hi
  have eq : z S = y S := prefix_eq hi hd1 hd1 hv hw hz hy hT
    (fun _ _ => rfl) same (right_mem_Icc.mpr hT.1)
  have he := (common_upstream p hd0 hv.policy hx.toIntegralSolution hz.toIntegralSolution
    (hx.bounds hd0 hv.policy hi) (hz.bounds hd1 hv.policy hi) _ hT).2.2
  have gx := growth_box hr hc hn hs hi hv hd0 hx
  have gy := growth_box hr hc hn hs hi hw hd1 hy
  have base : 5747 / 20000 * (x (101 / 100) 3)^2 +
      39 / 20000 * (x (101 / 100) 3)^3 ≤ 53 / 100 := by
    have hu := unloaded_at_step ha hb hd hi hv hx hlow
    have hu0 := (hx.bounds hd0 hv.policy hi (101 / 100) (by norm_num [horizon]) 3).1
    linarith only [pow_le_pow_left₀ hu0 hu 2, pow_le_pow_left₀ hu0 hu 3]
  have gap := cubic_decay ha hb hk hi hv hx hz (fun t h => (gx t h).1)
    (enzyme_four hd hi hv hd0 hx gx) (by norm_num) base S ⟨hS, si.2⟩
  rw [eq] at he gap
  have u := tight_unloaded ha hb hd hi hv hx gx (by linarith) hST hT4 g₀ j₀ h0
  have z' := tight_loaded ha hb hd hk hi hw hy gy (by linarith) hST hT4 g₁ j₁ h1
  have cap := enzyme_four hd hi hw hd1 hy gy S si
  rw [he] at u
  apply numerical (x S 3) (y S 3) (y S 2) (hx.bounds hd0 hv.policy hi _ hT 3).1 cap
  · linarith only [u]
  · linarith only [z']
  · linarith only [gap, ex]

/-- For an admitted choice of the fixed parameters and initial metabolite,
even perfect disclosure at 3.90 cannot suffice for the target at time 4.
This is a necessary limit for any guarantee over the whole family. -/
theorem cubic_deadline (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hr : p.rate = 51 / 1000) (hc : p.burden = 19 / 100)
    (hn : p.power = 2) (hs : p.scale = 1)
    (hi : Initial x₀) (hlow : x₀ 3 = 3 / 5)
    (hv : Schedule v) (hw : Schedule w)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (same : EqOn v w (Ico 0 (39 / 10)))
    (h0 : x 4 3 ≤ 6 / 5) (h1 : 4 / 5 ≤ y 4 3) : False := by
  refine cubic_obstruction ha hb hd hk hr hc hn hs hi hlow hv hw hx hy
    (C := 11115 / 10000) (D := 1229 / 1000) (J := 715 / 10000) (Z := 32 / 10000)
    same (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ h0 h1
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num
  intro u z F nn cap hu hz gap
  have sq := sq_nonneg (u - 1208 / 1000)
  linarith only [hu, hz, gap, cap, sq, mul_nonneg nn sq]

/-- For an admitted choice of the fixed parameters and initial metabolite,
even perfect disclosure at 2.935 cannot suffice for the target at time 3.
This is a necessary limit for any guarantee over the whole family. -/
theorem cubic_deadline_early (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hr : p.rate = 51 / 1000) (hc : p.burden = 19 / 100)
    (hn : p.power = 2) (hs : p.scale = 1)
    (hi : Initial x₀) (hlow : x₀ 3 = 3 / 5)
    (hv : Schedule v) (hw : Schedule w)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed w) x₀ y)
    (same : EqOn v w (Ico 0 (587 / 200)))
    (h0 : x 3 3 ≤ 6 / 5) (h1 : 4 / 5 ≤ y 3 3) : False := by
  refine cubic_obstruction ha hb hd hk hr hc hn hs hi hlow hv hw hx hy
    (C := 107108 / 100000) (D := 11431 / 10000) (J := 52 / 1000) (Z := 2086 / 100000)
    same (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ h0 h1
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num
  · apply exp_top <;> norm_num
  intro u z F nn cap hu hz gap
  have sq := sq_nonneg (u - 1194 / 1000)
  linarith only [hu, hz, gap, cap, sq, mul_nonneg nn sq]

end OneBitLimits
