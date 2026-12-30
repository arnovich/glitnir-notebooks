import PeriodicFlow.Compare
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A logarithmic barrier for a continuous integral subsolution. Only the
integral majorant is differentiated, even at zeros of the error norm. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem log_slope {w q k : ℝ} (hw : 0 < w) (hq : q ≤ 1) (le : q ≤ w) (hk : 0 ≤ k) :
    4 * (k*q/(4-2*q) / w) - 2 * (k*q/(4-2*q)) ≤ k := by
  have pos : 0 < 4-2*q := by linarith
  field_simp
  rw [mul_comm q 2]
  apply (div_le_iff₀ pos).mpr
  linarith only [mul_le_mul_of_nonneg_left le hk]

private theorem log_contact {t x : ℝ} {Q K : ℝ → ℝ}
    (ht : 0 ≤ t) (hx : 0 < x) (small : x < 1)
    (hq : ContinuousOn Q (Icc 0 t)) (hk : ContinuousOn K (Icc 0 t))
    (nn : ∀ s ∈ Icc (0:ℝ) t, 0 ≤ Q s ∧ 0 ≤ K s)
    (guard : ∀ s ∈ Icc (0:ℝ) t, Q s ≤ 1) (hit : Q t = 1)
    (bal : ∀ s ∈ Icc (0:ℝ) t, Q s ≤ x + ∫ r in (0:ℝ)..s, K r * Q r / (4 - 2*Q r)) :
    4 * Real.log (1/x) - 2 + 2*x ≤ ∫ s in (0:ℝ)..t, K s := by
  let f := fun s => K s * Q s / (4 - 2*Q s)
  let W := fun s => x + ∫ r in (0:ℝ)..s, f r
  have den (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : 0 < 4 - 2*Q s := by
    linarith only [guard s hs]
  have cf : ContinuousOn f (Icc 0 t) :=
    (hk.mul hq).div (continuousOn_const.sub (continuousOn_const.mul hq)) (fun s hs =>
      (den s hs).ne')
  have cw : ContinuousOn W (Icc 0 t) := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (cf.intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rw [uIcc_of_le ht] at hc
    exact continuousOn_const.add hc
  have pos (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : 0 < W s := by
    refine add_pos_of_pos_of_nonneg hx (intervalIntegral.integral_nonneg hs.1 ?_)
    intro r hr
    have hr' := Icc_subset_Icc (le_refl (0:ℝ)) hs.2 hr
    obtain ⟨a,b⟩ := nn r hr'
    exact div_nonneg (mul_nonneg b a) (den r hr').le
  have zero : W 0 = x := by simp [W]
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ht cw
    (show (1:ℝ) ∈ Icc (W 0) (W t) from
      ⟨zero.trans_le small.le,hit.symm.trans_le (bal t (right_mem_Icc.mpr ht))⟩)
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hu.2
  have nz := fun s hs => (pos s hs).ne'
  let H := fun s => 4 * Real.log (W s) - 2 * W s
  let h := fun s => 4 * (f s / W s) - 2 * f s
  have cH : ContinuousOn H (Icc 0 t) :=
    (continuousOn_const.mul (cw.log nz)).sub (continuousOn_const.mul cw)
  have ch : ContinuousOn h (Icc 0 t) :=
    (continuousOn_const.mul (cf.div cw nz)).sub (continuousOn_const.mul cf)
  have deriv (s : ℝ) (hs : s ∈ Ioo (0:ℝ) u) : HasDerivAt H (h s) s := by
    have hs' := Ioo_subset_Ioo (le_refl (0:ℝ)) hu.2 hs
    have d : HasDerivAt W (f s) s := by
      exact (intervalIntegral.integral_hasDerivAt_right
        ((cf.mono (Icc_subset_Icc le_rfl hs'.2.le)).intervalIntegrable_of_Icc hs.1.le)
        ((cf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs')
        (cf.continuousAt (Icc_mem_nhds hs'.1 hs'.2))).const_add x
    exact ((d.log (nz s (Ioo_subset_Icc_self hs'))).const_mul 4).sub (d.const_mul 2)
  have ih := (ch.mono sub).intervalIntegrable_of_Icc (μ := volume) hu.1
  have bound : H u - H 0 ≤ ∫ s in (0:ℝ)..u, K s := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 (cH.mono sub) deriv ih]
    exact intervalIntegral.integral_mono_on hu.1 ih
      ((hk.mono sub).intervalIntegrable_of_Icc hu.1) fun s hs =>
        log_slope (pos s (sub hs)) (guard s (sub hs)) (bal s (sub hs)) (nn s (sub hs)).2
  have kn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] K :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (nn s (Ioc_subset_Icc_self hs)).2
  have full := bound.trans (intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
    kn (hk.intervalIntegrable_of_Icc ht))
  simp only [H,zero,eq,Real.log_one] at full
  rw [one_div,Real.log_inv]
  linarith only [full]

/-- Reaching one requires a cost of at least the logarithmic threshold.
The comparison hypothesis is required only on prefixes at or below one. -/
theorem log_barrier {T x : ℝ} {Q K : ℝ → ℝ} (ht : 0 ≤ T) (hx : 0 < x) (small : x < 1)
    (hq : ContinuousOn Q (Icc 0 T)) (hk : ContinuousOn K (Icc 0 T))
    (nn : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ Q t ∧ 0 ≤ K t)
    (init : Q 0 ≤ x)
    (bal : ∀ t ∈ Icc (0:ℝ) T, (∀ s ∈ Icc (0:ℝ) t, Q s ≤ 1) →
      Q t ≤ x + ∫ s in (0:ℝ)..t, K s * Q s / (4 - 2*Q s))
    (pass : (∫ s in (0:ℝ)..T, K s) < 4*Real.log (1/x) - 2 + 2*x) :
    ∀ t ∈ Icc (0:ℝ) T, Q t < 1 := by
  have reach (r : ℝ) (hr : r ∈ Icc 0 T) (h : 1 ≤ Q r) :
      ∃ s ∈ Icc (0:ℝ) r, Q s = 1 :=
    intermediate_value_Icc hr.1 (hq.mono (Icc_subset_Icc le_rfl hr.2))
      ⟨init.trans small.le,h⟩
  intro r hr
  by_contra! h
  obtain ⟨s,hs,he⟩ := reach r hr h
  have compact : IsCompact (Icc (0:ℝ) T ∩ Q ⁻¹' {1}) :=
    isCompact_Icc.of_isClosed_subset
      (hq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu⟩ := compact.exists_isLeast ⟨s,⟨hs.1,hs.2.trans hr.2⟩,he⟩
  have hit : Q u = 1 := hu.1.2
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hu.1.1.2
  have guard : ∀ z ∈ Icc (0:ℝ) u, Q z ≤ 1 := by
    intro z hz
    by_contra! hzq
    obtain ⟨y,hy,hey⟩ := reach z (sub hz) hzq.le
    have huy : u ≤ y := hu.2 ⟨⟨hy.1,hy.2.trans (sub hz).2⟩,hey⟩
    exact hzq.ne ((congrArg Q (hz.2.antisymm (huy.trans hy.2))).trans hit).symm
  have lower := log_contact hu.1.1.1 hx small (hq.mono sub) (hk.mono sub)
    (fun s hs => nn s (sub hs)) guard hit
    (fun s hs => bal s (sub hs) (fun v hv => guard v (Icc_subset_Icc le_rfl hs.2 hv)))
  have kn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] K :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (nn s (Ioc_subset_Icc_self hs)).2
  exact (not_le.mpr pass) (lower.trans (intervalIntegral.integral_mono_interval le_rfl
    hu.1.1.1 hu.1.1.2 kn (hk.intervalIntegrable_of_Icc ht)))

end PeriodicFlow
