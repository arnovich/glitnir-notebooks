import PeriodicFlow.FarBound

/-! Logarithmic growth with a reserve for the accumulated palinstrophy.
The additive one covers the zero solution. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t δ : ℝ}

def crowdStock (δ N : ℝ) (u : ℝ → Spectrum) (t : ℝ) : ℝ :=
  1 + viscRate N u t + δ/4 * farDrain N u t

def crowdSlope (δ N : ℝ) (u : ℝ → Spectrum) (t : ℝ) : ℝ :=
  2 * (residenceTransfer N u t - residenceViscosity N u t) +
    δ/4 * residenceViscosity N u t

def crowdRatio (δ N : ℝ) (u : ℝ → Spectrum) (t : ℝ) : ℝ :=
  crowdSlope δ N u t / crowdStock δ N u t

def crowdSecond (δ N : ℝ) (u : ℝ → Spectrum) (t : ℝ) : ℝ :=
  crowdRatio δ N u t / (1 + Real.log (crowdStock δ N u t))

theorem crowd_stock_ge (N : ℝ) (u : ℝ → Spectrum) (ht : 0 ≤ t) (hd : 0 < δ) :
    1 + viscRate N u t ≤ crowdStock δ N u t :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (far_drain_nonneg N u ht))

theorem crowd_stock_one (N : ℝ) (u : ℝ → Spectrum) (ht : 0 ≤ t) (hd : 0 < δ) :
    1 ≤ crowdStock δ N u t :=
  (le_add_of_nonneg_right (visc_rate_nonneg _ _ _)).trans (crowd_stock_ge N u ht hd)

theorem crowd_stock_initial (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (δ : ℝ) :
    crowdStock δ (2^n) u 0 ≤ 1 + mass (velocity frequency Z)^2 := by
  simpa [crowdStock,farDrain] using add_le_add_right (transit_initial cut data) 1

theorem crowd_stock_cont (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (δ : ℝ) :
    ContinuousOn (crowdStock δ (2^n) u) (Icc 0 T) := by
  have c := intervalIntegral.continuousOn_primitive_interval'
    ((twice_visc_cont cut).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
  rw [uIcc_of_le ht] at c
  exact (continuousOn_const.add (visc_rate_cont cut)).add (continuousOn_const.mul c)

private theorem crowd_stock_deriv (cut : LogCut (2^n) T Z u f) (δ : ℝ)
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (crowdStock δ (2^n) u) (crowdSlope δ (2^n) u t) t := by
  have c := twice_visc_cont cut
  have d : HasDerivAt (farDrain (2^n) u) (residenceViscosity (2^n) u t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((c.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (c.continuousAt (Icc_mem_nhds ht.1 ht.2))
  exact ((residence_deriv cut ht).const_add 1).add (d.const_mul (δ/4))

theorem crowd_ratio_cont (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (hd : 0 < δ) :
    ContinuousOn (crowdRatio δ (2^n) u) (Icc 0 T) := by
  have slope : ContinuousOn (crowdSlope δ (2^n) u) (Icc 0 T) :=
    (continuousOn_const.mul (residence_cont cut)).add (continuousOn_const.mul (twice_visc_cont cut))
  exact slope.div (crowd_stock_cont cut ht δ)
    (fun t m => (zero_lt_one.trans_le (crowd_stock_one _ _ m.1 hd)).ne')

theorem crowd_log_change (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (hd : 0 < δ) :
    IntervalIntegrable (crowdRatio δ (2^n) u) volume 0 T ∧
    (∫ t in (0:ℝ)..T, crowdRatio δ (2^n) u t) =
      Real.log (crowdStock δ (2^n) u T) - Real.log (crowdStock δ (2^n) u 0) := by
  have nz (t : ℝ) (m : t ∈ Icc (0:ℝ) T) : crowdStock δ (2^n) u t ≠ 0 :=
    (zero_lt_one.trans_le (crowd_stock_one _ _ m.1 hd)).ne'
  have int := (crowd_ratio_cont cut ht hd).intervalIntegrable_of_Icc (μ := volume) ht
  exact ⟨int,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((crowd_stock_cont cut ht δ).log nz)
    (fun t m => (crowd_stock_deriv cut δ m).log (nz t (Ioo_subset_Icc_self m))) int⟩

theorem crowd_second_change (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (hd : 0 < δ) :
    IntervalIntegrable (crowdSecond δ (2^n) u) volume 0 T ∧
    (∫ t in (0:ℝ)..T, crowdSecond δ (2^n) u t) =
      Real.log (1 + Real.log (crowdStock δ (2^n) u T)) -
        Real.log (1 + Real.log (crowdStock δ (2^n) u 0)) := by
  have nz (t : ℝ) (m : t ∈ Icc (0:ℝ) T) : crowdStock δ (2^n) u t ≠ 0 :=
    (zero_lt_one.trans_le (crowd_stock_one _ _ m.1 hd)).ne'
  have pos (t : ℝ) (m : t ∈ Icc (0:ℝ) T) : 1 + Real.log (crowdStock δ (2^n) u t) ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (crowd_stock_one _ _ m.1 hd))).ne'
  have c := (continuousOn_const (c := (1:ℝ))).add ((crowd_stock_cont cut ht δ).log nz)
  have int := ((crowd_ratio_cont cut ht hd).div c pos).intervalIntegrable_of_Icc (μ := volume) ht
  refine ⟨int,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (c.log pos) ?_ int⟩
  intro t m
  have h := Ioo_subset_Icc_self m
  exact (((crowd_stock_deriv cut δ m).log (nz t h)).const_add 1).log (pos t h)

end PeriodicFlow
