import MissingBit.Comparison

/-! # Bounds for the original equations

The biomass rate has a continuous coefficient along the given path.
A positive integrating factor fixes the sign of the biomass, even when the
coefficient changes sign. Substrate and biomass together can only decrease.
These facts let us bound the two remaining coordinates without clipping.
-/

namespace MissingBit
open MeasureTheory Set

private theorem primitive_derivative {r : ℝ → ℝ} (hr : ContinuousOn r horizon)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 25) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, r s) (r t) t := by
  have hc := hr.mono (Icc_subset_Icc le_rfl ht.2.le)
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable_of_Icc ht.1.le)
    ((hr.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hr.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- Multiplication by exp(−∫a) keeps the product constant for f' = a f. -/
private theorem linear_nonnegative {f a : ℝ → ℝ}
    (h : Balance f (fun t => a t * f t)) (ha : ContinuousOn a horizon)
    (hf : 0 ≤ f 0) : ∀ t ∈ horizon, 0 ≤ f t := by
  let A (t : ℝ) := ∫ s in (0 : ℝ)..t, a s
  have hA : ContinuousOn A horizon := by
    have hi := intervalIntegral.continuousOn_primitive_interval'
      (ha.intervalIntegrable_of_Icc (μ := volume) start_mem.2) left_mem_uIcc
    rw [uIcc_of_le start_mem.2] at hi
    exact hi
  let y (t : ℝ) := f t * Real.exp (-A t)
  have hy : ContinuousOn y horizon := h.cont.mul (Real.continuous_exp.comp_continuousOn hA.neg)
  have deriv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 25) : HasDerivAt y 0 s := by
    have df : HasDerivAt f (a s * f s) s := by
      apply ((primitive_derivative (ha.mul h.cont) hs).const_add (f 0)).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
      exact sub_eq_iff_eq_add'.mp (h.change 0 start_mem z hz)
    have dA : HasDerivAt A (a s) s := primitive_derivative ha hs
    convert df.mul dA.neg.exp using 1
    change 0 = a s * f s * Real.exp (-A s) + f s * (Real.exp (-A s) * -a s)
    ring
  intro t ht
  have hy0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℝ)) ht.1 (hy.mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs => deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) intervalIntegrable_const
  have hprod : f t * Real.exp (-A t) = f 0 := by
    have heq : y t = y 0 := sub_eq_zero.mp (by simpa using hy0.symm)
    simpa [y, A] using heq
  exact nonneg_of_mul_nonneg_left (hf.trans_eq hprod.symm) (Real.exp_pos _)

/-- The saturation denominator stays positive on the real power domain. -/
private theorem growth_cont (p : Plant) {x : ℝ → State}
    (hc : ContinuousOn x horizon) (he : ∀ t ∈ horizon, 0 ≤ x t 2) :
    ContinuousOn (fun t => growth p (x t)) horizon := by
  have hpow : ContinuousOn (fun t => (x t 2) ^ p.power) horizon :=
    (continuousOn_pi.mp hc 2).rpow_const (fun _ _ => Or.inr (by linarith [p.hpower.1]))
  have hden (t : ℝ) (ht : t ∈ horizon) : p.scale ^ p.power + (x t 2) ^ p.power ≠ 0 :=
    (add_pos_of_pos_of_nonneg
      (Real.rpow_pos_of_pos (by linarith [p.hscale.1] : 0 < p.scale) _)
      (Real.rpow_nonneg (he t ht) _)).ne'
  have constant (c : ℝ) : ContinuousOn (fun _ : ℝ => c) horizon := continuousOn_const
  exact ((constant p.rate).mul (continuousOn_pi.mp hc 0)).mul
    ((constant 1).sub (((constant p.burden).mul hpow).div
      ((constant (p.scale ^ p.power)).add hpow) hden))

private theorem growth_factor (p : Plant) {z : State} (he : 0 ≤ z 2) :
    0 ≤ 1 - p.burden * (z 2) ^ p.power / (p.scale ^ p.power + (z 2) ^ p.power) := by
  have hpow := Real.rpow_nonneg he p.power
  have hscale := Real.rpow_pos_of_pos (by linarith [p.hscale.1] : 0 < p.scale) p.power
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hscale hpow), one_mul]
  exact (mul_le_of_le_one_left hpow (by linarith [p.hburden.2])).trans
    (le_add_of_nonneg_left hscale.le)

/-- A continuous denominator that starts positive cannot change sign without a zero. -/
private theorem positive_denominator {f : ℝ → ℝ} (hc : ContinuousOn f horizon)
    (h0 : 0 < f 0) (hn : ∀ t ∈ horizon, f t ≠ 0) : ∀ t ∈ horizon, 0 < f t := by
  intro t ht
  by_contra! h
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc' ht.1
    (hc.mono (Icc_subset_Icc le_rfl ht.2)) (show (0 : ℝ) ∈ Icc (f t) (f 0) from ⟨h, h0.le⟩)
  exact hn s ⟨hs.1, hs.2.trans ht.2⟩ heq

variable {d : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x₀ : State} {x : ℝ → State}

/-- The two transfer terms cancel in the total substrate plus biomass. -/
private theorem substrate_biomass (p : Plant) (hi : Initial x₀)
    (h : IntegralSolution (rhs p d u) x₀ x) (he : ∀ t ∈ horizon, 0 ≤ x t 2) :
    ∀ t ∈ horizon, x t 0 ∈ Icc (0 : ℝ) (101 / 100) ∧ x t 1 ∈ Icc (0 : ℝ) 2 := by
  have hx : ∀ t ∈ horizon, 0 ≤ x t 1 := by
    apply linear_nonnegative (a := fun t => growth p (x t) - p.loss) (h.coord 1)
      ((growth_cont p h.cont he).sub continuousOn_const)
    rw [h.start]
    linarith [hi.biomass.1]
  have hs : ∀ t ∈ horizon, 0 ≤ x t 0 := by
    apply (h.coord 0).nonneg
    · intro t ht hneg
      change 0 ≤ -growth p (x t) * x t 1
      apply mul_nonneg _ (hx t ht)
      apply neg_nonneg.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [p.hrate.1] : 0 ≤ p.rate) hneg.le)
        (growth_factor p (he t ht))
    · rw [h.start]
      linarith [hi.s.1]
  have hsum : ∀ t ∈ horizon, x t 0 + x t 1 ≤ 101 / 100 := by
    apply ((h.coord 0).add (h.coord 1)).le_const
    · intro t ht _
      change -growth p (x t) * x t 1 + (growth p (x t) - p.loss) * x t 1 ≤ 0
      linarith [mul_nonneg p.hloss.1 (hx t ht)]
    · rw [h.start]
      linarith [hi.s.2, hi.biomass.2]
  intro t ht
  exact ⟨⟨hs t ht, by linarith [hsum t ht, hx t ht]⟩,
    ⟨hx t ht, by linarith [hsum t ht, hs t ht]⟩⟩

/-- Every solution in the power and rational domains respects the full state box. -/
theorem physical_of_solution (p : Plant) (hd : Demand d) (hu : Policy u) (hi : Initial x₀)
    (h : IntegralSolution (rhs p d u) x₀ x) (he : ∀ t ∈ horizon, 0 ≤ x t 2)
    (hm : ∀ t ∈ horizon, 1 + p.k * x t 3 ≠ 0) : ∀ t ∈ horizon, Physical (x t) := by
  have hsx := substrate_biomass p hi h he
  have hg (t : ℝ) (ht : t ∈ horizon) : 0 ≤ growth p (x t) :=
    mul_nonneg (mul_nonneg (by linarith [p.hrate.1]) (hsx t ht).1.1) (growth_factor p (he t ht))
  have hE : ∀ t ∈ horizon, x t 2 ≤ 2 := by
    apply (h.coord 2).le_const
    · intro t ht habove
      change u t (x t 3) - (p.decay + growth p (x t)) * x t 2 ≤ 0
      linarith [(hu.bound t ht (x t 3)).2, mul_le_mul_of_nonneg_right
        (add_le_add p.hdecay.1 (hg t ht)) (he t ht)]
    · rw [h.start]
      linarith [hi.e.2]
  have hden : ∀ t ∈ horizon, 0 < 1 + p.k * x t 3 := by
    apply positive_denominator
      (continuousOn_const.add (continuousOn_const.mul (h.coord 3).cont)) _ hm
    change 0 < 1 + p.k * x 0 3
    rw [h.start]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.hk.1 (by linarith [hi.m.1]))
  have hM : ∀ t ∈ horizon, 0 ≤ x t 3 := by
    apply (h.coord 3).nonneg
    · intro t ht hneg
      change 0 ≤ p.a * x t 2 - (p.b + growth p (x t)) * x t 3 - removal p (d t) (x t 3)
      have hprod := mul_nonneg (by linarith [p.ha.1] : 0 ≤ p.a) (he t ht)
      have hdecay := mul_nonpos_of_nonneg_of_nonpos
        (by linarith [p.hb.1, hg t ht] : 0 ≤ p.b + growth p (x t)) hneg.le
      have hout : removal p (d t) (x t 3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hd.2 t ht).1 hneg.le) (hden t ht).le
      linarith
    · rw [h.start]
      linarith [hi.m.1]
  have hM' : ∀ t ∈ horizon, x t 3 ≤ 3 := by
    apply (h.coord 3).le_const
    · intro t ht habove
      change p.a * x t 2 - (p.b + growth p (x t)) * x t 3 - removal p (d t) (x t 3) ≤ 0
      linarith [mul_le_mul_of_nonneg_right p.ha.2 (he t ht), hE t ht,
        mul_le_mul_of_nonneg_right (add_le_add p.hb.1 (hg t ht)) (hM t ht),
        (removal_bounds p (hd.2 t ht) (hM t ht)).1]
    · rw [h.start]
      linarith [hi.m.2]
  intro t ht i
  fin_cases i
  · exact (hsx t ht).1
  · exact (hsx t ht).2
  · exact ⟨he t ht, hE t ht⟩
  · exact ⟨hM t ht, hM' t ht⟩

end MissingBit
