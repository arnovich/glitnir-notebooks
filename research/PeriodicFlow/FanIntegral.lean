import PeriodicFlow.FanTransfer

/-! Integrated absolute work of outward exchanges. Fixed selections give
continuous integrands. For varying selections we integrate a pointwise
bound without assuming regularity of the selection. -/
namespace PeriodicFlow
open Set MeasureTheory
open scoped InnerProductSpace

variable {n : ℕ} {Z : Spectrum} {u f : ℝ → Spectrum} {T B c : ℝ}

/-- Absolute work varies continuously along a solution for a fixed family of pairs. -/
theorem fan_abs_cont {N : ℝ} (cut : LogCut N T Z u f) (A : Fan) :
    ContinuousOn (fun t => fanAbs N A (velocity frequency (u t))) (Icc 0 T) := by
  let v := fun t => velocity frequency (u t)
  have cont (k : RefGrid) : ContinuousOn (fun t => v t k) (Icc 0 T) := cut.path.vel.cont k
  unfold fanAbs
  refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ => ?_
  by_cases sel : A k q
  · simp only [ite_eq_left sel]
    have work : ContinuousOn (fun t => Complex.I * ⟪refVector k, v t (k-q)⟫_ℂ *
        ⟪v t k, v t q⟫_ℂ) (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_const.inner (cont (k-q)))).mul ((cont k).inner (cont q))
    exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn work).neg).abs
  simp only [ite_eq_right sel]
  exact continuousOn_const

/-- At each time a different fan may dominate the integrand, provided all
the witnesses satisfy the same load bound. -/
theorem fan_integral_of_le (rule : FanAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : 0 < T) (hb : 0 ≤ B) (hc : 0 ≤ c)
    (cap : 4*B*mass Z^2 ≤ c^2) {g : ℝ → ℝ} (int : IntervalIntegrable g volume 0 T)
    (point : ∀ t ∈ Icc (0:ℝ) T, ∃ A : Fan,
      (∀ k q, A k q → frequency q ≤ frequency k) ∧
      (∀ q, (∑ k ∈ (log_finite ((2:ℝ)^n)).toFinset, fanWeight A k q) ≤ B * frequency q ^ 4) ∧
      g t ≤ fanAbs (2^n) A (velocity frequency (u t))) :
    (∫ t in (0:ℝ)..T, g t) ≤ c * farDrain (2^n) u T := by
  have visc := (twice_visc_cont cut).intervalIntegrable_of_Icc (μ := volume) ht.le
  rw [farDrain, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.le int (visc.const_mul c) fun t mem => ?_
  obtain ⟨A, ord, load, bound⟩ := point t mem
  exact bound.trans (fan_trim rule cut data mem hb hc cap A ord load)

/-- The integrated absolute work of a fixed fan costs at most c times
the integrated palinstrophy over the full interval. -/
theorem fan_integral (rule : FanAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : 0 < T) (hb : 0 ≤ B) (hc : 0 ≤ c)
    (cap : 4*B*mass Z^2 ≤ c^2) (A : Fan) (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    (load : ∀ q, (∑ k ∈ (log_finite ((2:ℝ)^n)).toFinset, fanWeight A k q) ≤ B * frequency q ^ 4) :
    (∫ t in (0:ℝ)..T, fanAbs (2^n) A (velocity frequency (u t))) ≤ c * farDrain (2^n) u T :=
  fan_integral_of_le rule cut data ht hb hc cap
    ((fan_abs_cont cut A).intervalIntegrable_of_Icc ht.le) (fun _ _ => ⟨A, ord, load, le_rfl⟩)

end PeriodicFlow
