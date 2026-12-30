import PeriodicFlow.SignedWorkBound

/-! A bounded decreasing reserve for each cutoff. The normalized fourth
moment gives a direct bound on the loss after weighting by the transfer. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def weightedRate (N : ℝ) (z : ℝ → Spectrum) (r : ℝ) :=
  residenceViscosity N z r / (2 * (1 + viscRate N z r))

def weightedMass (N : ℝ) (z : ℝ → Spectrum) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, weightedRate N z r

def weightedReserve (N : ℝ) (z : ℝ → Spectrum) (t : ℝ) :=
  Real.exp (-weightedMass N z t)

def weightedWork (N : ℝ) (z : ℝ → Spectrum) (A s t : ℝ) :=
  ∫ r in s..t, Real.exp (triPrefix N z A r) * viscRate N z r

variable {n : ℕ} {T s t A : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem weighted_rate_nonneg (N : ℝ) (z : ℝ → Spectrum) (t : ℝ) :
    0 ≤ weightedRate N z t :=
  div_nonneg (rise_viscosity_nonneg _ _ _)
    (mul_nonneg (by norm_num) (add_nonneg zero_le_one (visc_rate_nonneg _ _ _)))

theorem weighted_rate_cont (cut : LogCut (2^n) T Z z g) :
    ContinuousOn (weightedRate (2^n) z) (Icc 0 T) :=
  (twice_visc_cont cut).div (continuousOn_const.mul (continuousOn_const.add (visc_rate_cont cut)))
    (fun r _ => (mul_pos (by norm_num : (0:ℝ) < 2)
      (add_pos_of_pos_of_nonneg zero_lt_one (visc_rate_nonneg _ _ r))).ne')

theorem weighted_reserve_anti (cut : LogCut (2^n) T Z z g)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    weightedReserve (2^n) z t ≤ weightedReserve (2^n) z s :=
  Real.exp_le_exp.mpr (neg_le_neg (intervalIntegral.integral_mono_interval le_rfl hs st
    (Filter.Eventually.of_forall fun _ => weighted_rate_nonneg _ _ _)
    (((weighted_rate_cont cut).mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc
      (hs.trans st))))

theorem weighted_primitive_cont {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 T)) (ht : 0 ≤ T) :
    ContinuousOn (fun t => ∫ r in (0:ℝ)..t, f r) (Icc 0 T) := by
  have b := intervalIntegral.continuousOn_primitive_interval'
    (cf.intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
  rwa [uIcc_of_le ht] at b

private theorem weighted_primitive_deriv {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 T))
    (hr : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun x => ∫ r in (0:ℝ)..x, f r) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((cf.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((cf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t hr)
    (cf.continuousAt (Icc_mem_nhds hr.1 hr.2))

/-- The extra half of viscosity in the balance pays the normalized fourth moment. -/
theorem weighted_prefix (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ha : 0 ≤ A) (ht : t ∈ Icc (0:ℝ) T) :
    Real.log (1 + viscRate (2^n) z t) - Real.log (1 + viscRate (2^n) z 0) +
      weightedMass (2^n) z t ≤ triPrefix (2^n) z A t + (500000 + 4*A) * (mass Z^2/2) := by
  let N := (2:ℝ)^n
  let C := 500000 + 4*A
  let d := fun r => 1 + viscRate N z r
  let v := fun r => 2 * (residenceTransfer N z r - residenceViscosity N z r)
  have pd (r) : 0 < d r := add_pos_of_pos_of_nonneg zero_lt_one (visc_rate_nonneg _ _ _)
  have cd : ContinuousOn d (Icc 0 T) := continuousOn_const.add (visc_rate_cont cut)
  have cv : ContinuousOn v (Icc 0 T) := continuousOn_const.mul (residence_cont cut)
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  let right := fun r => triPrefixRate N z A r + C * viscRate N z r
  have slope (r : ℝ) (hr : r ∈ Icc (0:ℝ) t) :
      v r / d r + weightedRate N z r ≤ right r := by
    apply (mul_le_mul_iff_right₀ (pd r)).mp
    have ident : d r * weightedRate N z r = residenceViscosity N z r / 2 := by
      change d r * (residenceViscosity N z r / (2 * d r)) = _
      field_simp [(pd r).ne']
    rw [mul_add,mul_div_cancel₀ _ (pd r).ne',ident]
    exact twice_rate cut data (sub hr) ha
  have a : IntervalIntegrable (fun r => v r / d r) volume 0 t :=
    ((cv.div cd fun r _ => (pd r).ne').mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have b := ((weighted_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have c := ((tri_prefix_cont cut A).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have e := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have pay := intervalIntegral.integral_mono_on ht.1 (a.add b) (c.add (e.const_mul C)) slope
  have der (r : ℝ) (hr : r ∈ Ioo (0:ℝ) t) :
      HasDerivAt (fun x => Real.log (d x)) (v r / d r) r :=
    ((residence_deriv cut ⟨hr.1,hr.2.trans_le ht.2⟩).const_add 1).log (pd r).ne'
  rw [intervalIntegral.integral_add a b,intervalIntegral.integral_add c (e.const_mul C),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((cd.log fun r _ => (pd r).ne').mono sub) der a] at pay
  exact pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (show viscLoss N z t ≤ mass Z^2/2 by
      unfold N
      linarith only [visc_loss_bound cut data (by positivity) ht]) (by unfold C; positivity)))

theorem weighted_drop (cut : LogCut (2^n) T Z z g) (hs : 0 ≤ s) (st : s ≤ t)
    (ht : t ≤ T) :
    (∫ r in s..t, weightedReserve (2^n) z r * weightedRate (2^n) z r) =
      weightedReserve (2^n) z s - weightedReserve (2^n) z t := by
  have c := weighted_rate_cont cut
  have ce : ContinuousOn (weightedReserve (2^n) z) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn
      (weighted_primitive_cont c (hs.trans (st.trans ht))).neg
  have der (r : ℝ) (hr : r ∈ Ioo s t) :
      HasDerivAt (fun x => -weightedReserve (2^n) z x)
        (weightedReserve (2^n) z r * weightedRate (2^n) z r) r := by
    have d := (weighted_primitive_deriv c ⟨hs.trans_lt hr.1,hr.2.trans_le ht⟩).neg.exp.neg
    simpa only [weightedReserve,weightedMass,Pi.neg_apply,mul_neg,neg_neg] using! d
  have sub := Icc_subset_Icc hs ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st (ce.neg.mono sub) der
    (((ce.mul c).mono sub).intervalIntegrable_of_Icc st)]
  simp only [Pi.neg_apply]
  ring

end PeriodicFlow
