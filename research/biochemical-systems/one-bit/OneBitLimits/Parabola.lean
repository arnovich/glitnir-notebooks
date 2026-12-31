import MissingBit

/-! # A necessary cost in separation for a shared production schedule

For one admitted linear removal law write U for the no-load metabolite and
V for the loaded one. An upper bound on the common enzyme input forces
a lower bound on U − V in terms of U². This applies to every measurable
production schedule and uses no assumption about tracking.
-/

namespace OneBitLimits
open MissingBit Set Filter MeasureTheory
open scoped Topology

variable {p : Plant} {x₀ : State} {v d : ℝ → ℝ} {x y : ℝ → State}

/-- The enzyme cannot cross 1.783 even at the maximal production rate. -/
theorem enzyme_ceiling (hd : p.decay = 202 / 25) (hi : Initial x₀)
    (hv : Schedule v) (hdem : Demand d) (hx : Run p d (fixed v) x₀ x) :
    ∀ t ∈ horizon, x t 2 ≤ 1783 / 1000 := by
  apply (hx.toIntegralSolution.coord 2).le_const
  · intro t ht he
    change v t - (p.decay + growth p (x t)) * x t 2 ≤ 0
    have hg := (growth_bounds p (hx.bounds hdem hv.policy hi t ht)).1
    rw [hd]
    linarith [(hv.2 t ht).2, mul_nonneg hg (by linarith : 0 ≤ x t 2)]
  · rw [hx.toIntegralSolution.start]
    linarith [hi.e.2]

private theorem unloaded_ceiling (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x) :
    ∀ t ∈ horizon, x t 3 ≤ 7 / 4 := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  apply (hx.toIntegralSolution.coord 3).le_const
  · intro t ht hm
    change p.a * x t 2 - (p.b + growth p (x t)) * x t 3 -
      removal p (load (101 / 100) 1 false t) (x t 3) ≤ 0
    have hg := (growth_bounds p (hx.bounds hd0 hv.policy hi t ht)).1
    simp only [ha, hb, load, Bool.false_and, Bool.false_eq_true, ite_false, removal, zero_mul,
      zero_div, sub_zero]
    linarith [enzyme_ceiling hd hi hv hd0 hx t ht, mul_nonneg hg (by linarith : 0 ≤ x t 3)]
  · rw [hx.toIntegralSolution.start]
    linarith [hi.m.2]

private theorem coordinate_deriv {f r : ℝ → ℝ} {a : ℝ} (bal : Balance f r)
    (ha : 0 ≤ a) (hc : ∀ t ∈ Ioo a 25, ContinuousAt r t) :
    ∀ t ∈ Ioo a 25, HasDerivAt f (r t) t := by
  intro t ht
  have h0 := ha.trans_lt ht.1
  have hI := bal.integrable.mono_set (within_horizon start_mem ⟨h0.le, ht.2.le⟩)
  have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo hc t ht
  have hh := intervalIntegral.integral_hasDerivAt_right hI hm (hc t ht)
  apply (hh.const_add (f 0)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds h0 ht.2] with s hs
  linarith [bal.change 0 start_mem s hs]

/-- Production may jump, but it does not enter the last rate directly. -/
private theorem metabolite_deriv {a : ℝ} (hx : Run p d (fixed v) x₀ x)
    (ha : 0 ≤ a) (hd : ∀ t ∈ Ioo a 25, ContinuousAt d t) :
    ∀ t ∈ Ioo a 25, HasDerivAt (fun s => x s 3) (rhs p d (fixed v) t (x t) 3) t := by
  apply coordinate_deriv (hx.toIntegralSolution.coord 3) ha
  intro t ht
  have mem : horizon ∈ 𝓝 t := Icc_mem_nhds (ha.trans_lt ht.1) ht.2
  have coord (i : Fin 4) : ContinuousAt (fun s => x s i) t :=
    (hx.toIntegralSolution.coord i).cont.continuousAt mem
  have constant (c : ℝ) : ContinuousAt (fun _ : ℝ => c) t := continuousAt_const
  have pow := (coord 2).rpow_const (p := p.power) (Or.inr (by linarith [p.hpower.1]))
  have hscale : 0 < p.scale := by linarith [p.hscale.1]
  have hden : 0 < p.scale ^ p.power + (x t 2) ^ p.power :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hscale _)
      (Real.rpow_nonneg (hx.enzyme t (mem_of_mem_nhds mem)) _)
  have hg : ContinuousAt (fun s => growth p (x s)) t :=
    ((constant p.rate).mul (coord 0)).mul ((constant 1).sub
      (((constant p.burden).mul pow).div ((constant _).add pow) hden.ne'))
  have hr : ContinuousAt (fun s => removal p (d s) (x s 3)) t :=
    ((hd t ht).mul (coord 3)).div ((constant 1).add ((constant p.k).mul (coord 3)))
      (hx.defined t (mem_of_mem_nhds mem))
  exact (((constant p.a).mul (coord 2)).sub (((constant p.b).add hg).mul (coord 3))).sub hr

theorem ordered (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed v) x₀ y) :
    ∀ t ∈ horizon, 0 ≤ x t 3 - y t 3 := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have px := hx.bounds hd0 hv.policy hi
  have py := hy.bounds hd1 hv.policy hi
  have up := common_upstream p hd0 hv.policy hx.toIntegralSolution hy.toIntegralSolution px py
  have dg := (hx.toIntegralSolution.coord 3).add ((hy.toIntegralSolution.coord 3).mul (-1))
  have dg' := dg.nonneg (by
    intro t ht h
    obtain ⟨hs, _, he⟩ := up t ht
    have hg := (growth_bounds p (py t ht)).1
    have hl := (removal_bounds p (hd1.2 t ht) (py t ht 3).1).1
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (by linarith [p.hb.1] : 0 ≤ p.b + growth p (y t)) (by linarith : x t 3 - y t 3 ≤ 0)
    change 0 ≤ field p 0 (v t) (x t) 3 + -1 * field p (load (101 / 100) 1 true t) (v t) (y t) 3
    linarith only [gap_identity p (load (101 / 100) 1 true t) (v t) (x t) (y t) hs he,
      hmul, hl]) (by rw [hx.toIntegralSolution.start, hy.toIntegralSolution.start]; linarith)
  simpa only [neg_one_mul, sub_eq_add_neg] using dg'

private theorem strict_decay {u z e g : ℝ} (hu : 0 ≤ u) (he : e ≤ 1783 / 1000)
    (hg : 0 ≤ g) (hw : 0 < 143 / 500 * u ^ 2 - (u - z)) :
    143 / 500 * (2 * u * (99 / 100 * e - (101 / 100 + g) * u)) -
      ((99 / 100 * e - (101 / 100 + g) * u) -
      (99 / 100 * e - (101 / 100 + g) * z - 101 / 100 * z)) <
      -2 * (143 / 500 * u ^ 2 - (u - z)) := by
  have production := mul_nonpos_of_nonneg_of_nonpos hu
    (by linarith : 2 * (143 / 500) * (99 / 100 * e) - 101 / 100 ≤ 0)
  linarith only [production, hw, mul_nonneg hg hw.le, mul_nonneg hg (sq_nonneg u)]

private theorem step_continuous (bit : Bool) :
    ∀ t ∈ Ioo (1 : ℝ) 25, ContinuousAt (load (101 / 100) 1 bit) t := by
  intro t ht
  apply (continuousAt_const (y := load (101 / 100) 1 bit t)).congr
  filter_upwards [Ici_mem_nhds ht.1] with s hs
  simp [load, ht.1.le, show 1 ≤ s from hs]

/-- The fourth component remains differentiable after the possible step
even when the two production schedules subsequently differ. -/
theorem step_metabolite_deriv {bit : Bool}
    (hx : Run p (load (101 / 100) 1 bit) (fixed v) x₀ x) :
    ∀ t ∈ Ioo (1 : ℝ) 25, HasDerivAt (fun s => x s 3)
      (rhs p (load (101 / 100) 1 bit) (fixed v) t (x t) 3) t :=
  metabolite_deriv hx (by norm_num) (step_continuous bit)

/-- At every positive value the defect W decays strictly faster than e⁻²ᵗ. -/
private theorem parabola_decay (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed v) x₀ y)
    {A : ℝ} (hA : 0 < A)
    (hbase : 143 / 500 * (x (101 / 100) 3) ^ 2 ≤ A) :
    ∀ t ∈ Icc (101 / 100 : ℝ) 25,
      143 / 500 * (x t 3) ^ 2 - (x t 3 - y t 3) ≤ A * Real.exp (-2 * (t - 101 / 100)) := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hd1 := demand_load (α := 101 / 100) (by norm_num) 1 true
  have px := hx.bounds hd0 hv.policy hi
  have py := hy.bounds hd1 hv.policy hi
  have up := common_upstream p hd0 hv.policy hx.toIntegralSolution hy.toIntegralSolution px py
  let u := fun t => x t 3
  let z := fun t => y t 3
  let w := fun t => 143 / 500 * u t ^ 2 - (u t - z t)
  let r := fun t => rhs p (load (101 / 100) 1 false) (fixed v) t (x t) 3
  let q := fun t => rhs p (load (101 / 100) 1 true) (fixed v) t (y t) 3
  let w' := fun t => 143 / 500 * (2 * u t * r t) - (r t - q t)
  let B := fun t : ℝ => A * Real.exp (-2 * (t - 101 / 100))
  have hw : ContinuousOn w (Icc (101 / 100) 25) := by
    have sub : Icc (101 / 100 : ℝ) 25 ⊆ horizon := Icc_subset_Icc (by norm_num) le_rfl
    have cu := (hx.toIntegralSolution.coord 3).cont.mono sub
    have cz := (hy.toIntegralSolution.coord 3).cont.mono sub
    exact (continuousOn_const.mul (cu.pow 2)).sub (cu.sub cz)
  have hw' : ∀ t ∈ Ico (101 / 100 : ℝ) 25, HasDerivWithinAt w (w' t) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Ioo (1 : ℝ) 25 := ⟨by linarith [ht.1], ht.2⟩
    have du := step_metabolite_deriv hx t ht'
    have dz := step_metabolite_deriv hy t ht'
    have dw := ((du.fun_pow 2).const_mul (143 / 500)).sub (du.sub dz)
    norm_num at dw
    exact dw.hasDerivWithinAt
  have base : w (101 / 100) ≤ B (101 / 100) := by
    have hgap := ordered hi hv hx hy (101 / 100) (by norm_num [horizon])
    simp [B, w, u, z]
    linarith
  have dB : ∀ t : ℝ, HasDerivAt B (-2 * B t) t := by
    intro t
    have h := ((((hasDerivAt_id' t).sub_const (101 / 100)).const_mul (-2)).exp).const_mul A
    convert h using 1
    unfold B
    ring
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary hw hw' base dB ?_ ht
  intro s hs hwB
  have hs' : s ∈ horizon := ⟨by linarith [hs.1], hs.2.le⟩
  have h1 : 1 ≤ s := by linarith [hs.1]
  have hwpos : 0 < w s := hwB.symm ▸ mul_pos hA (Real.exp_pos _)
  obtain ⟨hs0, _, hs2⟩ := up s hs'
  have hg : growth p (y s) = growth p (x s) := by unfold growth; rw [hs0, hs2]
  rw [← hwB]
  change 143 / 500 * (2 * x s 3 *
      (p.a * x s 2 - (p.b + growth p (x s)) * x s 3 - removal p 0 (x s 3))) -
    ((p.a * x s 2 - (p.b + growth p (x s)) * x s 3 - removal p 0 (x s 3)) -
      (p.a * y s 2 - (p.b + growth p (y s)) * y s 3 -
        removal p (load (101 / 100) 1 true s) (y s 3))) < -2 * w s
  rw [hg, ← hs2, ha, hb]
  simp only [removal, hk, load, h1, decide_true, Bool.true_and, ite_true, zero_mul,
    add_zero, div_one, sub_zero]
  exact strict_decay (px s hs' 3).1 (enzyme_ceiling hd hi hv hd0 hx s hs')
    (growth_bounds p (px s hs')).1 hwpos

/-- A rational lower bound on exp, obtained by applying 1+x ≤ exp x to 100 pieces. -/
private theorem exp_hundred (s : ℝ) (hs : 0 ≤ s / 100 + 1) :
    (s / 100 + 1)^100 ≤ Real.exp s := by
  calc
    _ ≤ Real.exp (s / 100)^100 := pow_le_pow_left₀ hs (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring

/-- All admitted initial conditions, with a fixed maximal step and linear removal.
The two histories share only the initial condition, parameters and schedule.
The inequality follows without any prior assumption on their tracking performance. -/
theorem parabola (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed v) x₀ y) :
    ∀ t ∈ Icc (39 / 10 : ℝ) 25, 143 / 500 * (x t 3)^2 - (x t 3 - y t 3) ≤ 1 / 250 := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hs : (101 / 100 : ℝ) ∈ horizon := by norm_num [horizon]
  have hbase : 143 / 500 * (x (101 / 100) 3)^2 ≤ 1 := by
    have hu := unloaded_ceiling ha hb hd hi hv hx _ hs
    have hu0 := (hx.bounds hd0 hv.policy hi _ hs 3).1
    linarith [pow_le_pow_left₀ hu0 hu 2]
  intro t ht
  apply (parabola_decay ha hb hd hk hi hv hx hy (by norm_num) hbase t
    ⟨by linarith [ht.1], ht.2⟩).trans
  have h : Real.exp (-2 * (t - 101 / 100)) ≤ 1 / 250 := by
    apply (Real.exp_le_exp.mpr (by linarith [ht.1] :
      -2 * (t - 101 / 100) ≤ -(289 / 50))).trans
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num)
      (exp_hundred (289 / 50) (by norm_num)))
  linarith

/-- Starting at the bottom of the admitted initial interval limits the
amount of metabolite accumulated by time 1.01, even under maximal input. -/
theorem unloaded_at_step (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x) (hlow : x₀ 3 = 3 / 5) :
    x (101 / 100) 3 ≤ 27 / 20 := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have px := hx.bounds hd0 hv.policy hi
  let r := fun t => rhs p (load (101 / 100) 1 false) (fixed v) t (x t) 3
  have rate : ∀ t ∈ horizon, r t < 101 / 100 * (7 / 4 - x t 3) := by
    intro t ht
    change p.a * x t 2 - (p.b + growth p (x t)) * x t 3 - removal p 0 (x t 3) < _
    simp only [ha, hb, removal, zero_mul, zero_div, sub_zero]
    linarith [enzyme_ceiling hd hi hv hd0 hx t ht,
      mul_nonneg (growth_bounds p (px t ht)).1 (px t ht 3).1]
  have sub : Icc (1 / 200 : ℝ) (101 / 100) ⊆ horizon :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have initial : x (1 / 200) 3 ≤ 61 / 100 := by
    have slope := ((hx.toIntegralSolution.coord 3).mul (-1)).gain
      (δ := -2) start_mem (b := 1 / 200) (by norm_num [horizon]) (by norm_num) (by
        intro t ht
        have ht' : t ∈ horizon := ⟨ht.1.le, by linarith [ht.2]⟩
        change -2 ≤ -1 * r t
        linarith [rate t ht', (px t ht' 3).1])
    rw [hx.toIntegralSolution.start, hlow] at slope
    linarith
  let B := fun t : ℝ => 7 / 4 - 57 / 50 * Real.exp (-(101 / 100) * (t - 1 / 200))
  have base : x (1 / 200) 3 ≤ B (1 / 200) := by
    simp [B]
    linarith
  have dB : ∀ t : ℝ, HasDerivAt B (101 / 100 * (7 / 4 - B t)) t := by
    intro t
    have h := (((((hasDerivAt_id' t).sub_const (1 / 200)).const_mul
      (-(101 / 100))).exp).const_mul (57 / 50)).const_sub (7 / 4)
    convert h using 1
    unfold B
    ring
  have du : ∀ t ∈ Ico (1 / 200 : ℝ) (101 / 100),
      HasDerivWithinAt (fun s => x s 3) (r t) (Ici t) t := by
    intro t ht
    have hcont : ∀ s ∈ Ioo (0 : ℝ) 25, ContinuousAt (load (101 / 100) 1 false) s :=
      fun _ _ => continuousAt_const (y := 0)
    exact (metabolite_deriv hx le_rfl hcont t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt
  have hs : (101 / 100 : ℝ) ∈ Icc (1 / 200) (101 / 100) := by norm_num
  apply (image_le_of_deriv_right_lt_deriv_boundary
    ((hx.toIntegralSolution.coord 3).cont.mono sub) du base dB (by
      intro t ht h
      rw [← h]
      exact rate t (sub (Ico_subset_Icc_self ht))) hs).trans
  unfold B
  have hl := exp_hundred (-(101 / 100) * (101 / 100 - 1 / 200)) (by norm_num)
  linarith

/-- At the lowest admitted initial metabolite, the separation already
prevents the common schedule from keeping both runs in band at time 3. -/
theorem parabola_early (ha : p.a = 99 / 100) (hb : p.b = 101 / 100)
    (hd : p.decay = 202 / 25) (hk : p.k = 0)
    (hi : Initial x₀) (hv : Schedule v)
    (hx : Run p (load (101 / 100) 1 false) (fixed v) x₀ x)
    (hy : Run p (load (101 / 100) 1 true) (fixed v) x₀ y) (hlow : x₀ 3 = 3 / 5) :
    ∀ t ∈ Icc (299 / 100 : ℝ) 25,
      143 / 500 * (x t 3)^2 - (x t 3 - y t 3) ≤ 11 / 1000 := by
  have hd0 := demand_load (α := 101 / 100) (by norm_num) 1 false
  have hs : (101 / 100 : ℝ) ∈ horizon := by norm_num [horizon]
  have hbase : 143 / 500 * (x (101 / 100) 3)^2 ≤ 21 / 40 := by
    have hu := unloaded_at_step ha hb hd hi hv hx hlow
    have hu0 := (hx.bounds hd0 hv.policy hi _ hs 3).1
    linarith [pow_le_pow_left₀ hu0 hu 2]
  intro t ht
  apply (parabola_decay ha hb hd hk hi hv hx hy (by norm_num) hbase t
    ⟨by linarith [ht.1], ht.2⟩).trans
  have h : Real.exp (-2 * (t - 101 / 100)) ≤ 1 / 48 := by
    apply (Real.exp_le_exp.mpr (by linarith [ht.1] :
      -2 * (t - 101 / 100) ≤ -(99 / 25))).trans
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num)
      (exp_hundred (99 / 25) (by norm_num)))
  linarith

end OneBitLimits
