import PeriodicFlow.BurstLoss
import PeriodicFlow.NeighbourStock
import PeriodicFlow.TriConvolution

/-! Integrated transfer during an enstrophy rise. A common convolution
majorant covers the full nonlinear term and arbitrary signed jump masks.
Both energy loss and palinstrophy are charged only on the chosen interval. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t A h : ℝ}

private theorem burst_point (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    {r : ℝ} (mem : r ∈ Icc (0:ℝ) T)
    (w : RefGrid → ℝ) (hw : BandWeight w) (cap : ∀ q, w q ≤ frequency q)
    (keep : RefGrid → RefGrid → Prop) [DecidableRel keep]
    (order : ∀ k q, keep k q → w q ≤ w k) (x : ℝ) (hx : 0 ≤ x) :
    |∑ k ∈ (log_finite (2^n)).toFinset,
      ∑ q ∈ (log_finite (2^n)).toFinset with keep k q,
        (w k ^ 2 - w q ^ 2) * triExchange (velocity frequency (u r)) k q| * x ≤
      residenceViscosity (2^n) u r + (x^2/4) * (logSize u r ^ 2 * viscRate (2^n) u r) := by
  let S := (log_finite (2^n)).toFinset
  let v := velocity frequency (u r)
  let C := fun k => ∑ q ∈ S, ‖v (k-q)‖ * (frequency q * ‖v q‖)
  have phys : PhysicalData v := cut.physical data (by positivity) r mem
  have off (k : RefGrid) (hk : k ∉ S) : v k = 0 := by
    have out := lt_of_not_ge (fun h : frequency k ≤ 2^n => hk ((log_finite _).mem_toFinset.mpr h))
    simp [v,velocity,cut.support r mem k out]
  have conv : (∑ k ∈ S, C k ^ 2) ≤ logSize u r ^ 2 * viscRate (2^n) u r :=
    tri_convolution S off
  have small := mul_le_mul_of_nonneg_left conv (by positivity : 0 ≤ x^2/4)
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hx)
    (le_trans ?_ (add_le_add (le_refl _) small))
  unfold residenceViscosity
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have row : |∑ q ∈ S with keep k q, (w k^2 - w q^2) * triExchange v k q| ≤
      frequency k ^ 2 * ‖v k‖ * C k := by
    unfold C
    rw [Finset.sum_filter, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    have fq := frequency_nonneg q
    split
    · rename_i h
      have lo := sub_nonneg.mpr (pow_le_pow_left₀ (hw.nonneg q) (order k q h) 2)
      have hi := (sub_le_self (w k ^ 2) (sq_nonneg (w q))).trans
        (pow_le_pow_left₀ (hw.nonneg k) (cap k) 2)
      rw [abs_mul, abs_of_nonneg lo, mul_assoc (frequency k ^ 2)]
      exact mul_le_mul hi (tri_kernel phys k q) (abs_nonneg _) (sq_nonneg _)
    rw [abs_zero]
    positivity
  refine (mul_le_mul_of_nonneg_right row hx).trans ?_
  change _ ≤ frequency k ^ 4 * ‖v k‖ ^ 2 + x^2/4 * C k ^ 2
  linarith only [sq_nonneg (frequency k ^ 2 * ‖v k‖ - x/2 * C k)]

private theorem burst_integrated (cut : LogCut (2^n) T Z u f)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    {F : ℝ → ℝ} (cont : ContinuousOn F (Icc 0 T))
    (point : ∀ r ∈ Icc s t, ∀ x : ℝ, 0 ≤ x →
      |F r| * x ≤ residenceViscosity (2^n) u r +
        (x^2/4) * (logSize u r ^ 2 * viscRate (2^n) u r)) :
    (∫ r in s..t, F r)^4 ≤
      2000000 * (∫ r in s..t, viscRate (2^n) u r ^ 3) *
        (∫ r in s..t, residenceViscosity (2^n) u r)^3 := by
  let D := viscRate (2^n) u
  let q := fun r => logSize u r ^ 2 * D r
  let Q := ∫ r in s..t, residenceViscosity (2^n) u r
  let I := ∫ r in s..t, F r
  let B := ∫ r in s..t, q r
  let J := ∫ r in s..t, D r ^ 3
  have mass : ContinuousOn q (Icc 0 T) := (cut.path.vel.total.pow 2).mul (visc_rate_cont cut)
  have sub := Icc_subset_Icc hs ht
  have i := (cont.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have j := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have k := (mass.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have cubic : ContinuousOn (fun r => D r ^ 3) (Icc 0 T) := (visc_rate_cont cut).pow 3
  have l := (cubic.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have nn : 0 ≤ B := intervalIntegral.integral_nonneg st (fun _ _ =>
    mul_nonneg (sq_nonneg _) (visc_rate_nonneg _ _ _))
  have jn : 0 ≤ J := intervalIntegral.integral_nonneg st (fun _ _ =>
    pow_nonneg (visc_rate_nonneg _ _ _) 3)
  have qbound : B^2 ≤ 2000000 * J * Q := by
    rw [show 2000000 * J = 4 * (500000 * J) by ring]
    apply twice_quadratic nn (by positivity)
    intro x hx
    have est := intervalIntegral.integral_mono_on st (k.mul_const x)
      (j.add (l.const_mul (500000*x^2))) fun r hr => by
        have h := rise_absorb cut (sub hr) (mul_nonneg hx (visc_rate_nonneg (2^n) u r))
        change logSize u r ^ 2 * viscRate (2^n) u r * x ≤
          residenceViscosity (2^n) u r + 500000*x^2 * viscRate (2^n) u r ^ 3
        linarith only [h]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add j (l.const_mul _),
      intervalIntegral.integral_const_mul] at est
    unfold B J Q
    linarith only [est]
  have square : I^2 ≤ B * Q := by
    rw [← sq_abs, show B = 4 * (B/4) by ring]
    apply twice_quadratic (abs_nonneg _) (by positivity)
    intro x hx
    refine (mul_le_mul_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs st)
      hx).trans ?_
    have est := intervalIntegral.integral_mono_on st (i.abs.mul_const x)
      (j.add (k.const_mul (x^2/4))) fun _ hr => point _ hr x hx
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add j (k.const_mul _),
      intervalIntegral.integral_const_mul] at est
    unfold B Q
    linarith only [est]
  refine le_trans (le_of_eq (show I^4 = (I^2)^2 by ring))
    ((pow_le_pow_left₀ (sq_nonneg _) square 2).trans ?_)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right qbound (sq_nonneg Q)).trans ?_
  change 2000000 * J * Q * Q ^ 2 ≤ 2000000 * J * Q ^ 3
  exact le_of_eq (by ring)

/-- The mask may be chosen separately for every observed interval. -/
theorem burst_cubic_work (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (w : RefGrid → ℝ)
    (hw : BandWeight w) (cap : ∀ q, w q ≤ frequency q) (hh : 0 ≤ h) (η : ℝ) :
    (jumpWork (2^n) u w h η t - jumpWork (2^n) u w h η s)^4 ≤
    2000000 * (∫ r in s..t, viscRate (2^n) u r ^ 3) *
      (farDrain (2^n) u t - farDrain (2^n) u s)^3 := by
  have cont := jump_rate_cont cut w h η
  unfold jumpWork
  rw [burst_drain_eq cut hs st ht, intervalIntegral.integral_interval_sub_left
    ((cont.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
    ((cont.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)]
  apply burst_integrated cut hs st ht cont
  intro r hr
  refine burst_point cut data (Icc_subset_Icc hs ht hr) w hw cap
    (fun k q => h < frequency q ∧ h < frequency k - frequency q ∧
      η * w q ^ 2 < (frequency k - frequency q)^3) ?_
  intro k q hq
  exact hw.mono (by linarith only [hh,hq.2.1])

/-- The same expense bound controls the entire enstrophy transfer. -/
theorem burst_cubic_full_work (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    (∫ r in s..t, residenceTransfer (2^n) u r)^4 ≤
    2000000 * (∫ r in s..t, viscRate (2^n) u r ^ 3) *
      (farDrain (2^n) u t - farDrain (2^n) u s)^3 := by
  have cont : ContinuousOn (residenceTransfer (2^n) u) (Icc 0 T) := band_flow_cont cut frequency
  rw [burst_drain_eq cut hs st ht]
  apply burst_integrated cut hs st ht cont
  intro r hr
  have mem := Icc_subset_Icc hs ht hr
  have hw : BandWeight frequency := ⟨frequency_nonneg, fun le => le, fun _ => le_rfl⟩
  have eq : residenceTransfer (2^n) u r = triFlow (2^n) u (fun k => frequency k^2) r := rfl
  rw [eq,tri_gap cut data (by positivity) mem]
  refine burst_point cut data mem frequency hw (fun _ => le_rfl)
    (fun k q => frequency q ^ 2 < frequency k ^ 2) ?_
  intro k q hq
  exact (sq_le_sq₀ (frequency_nonneg q) (frequency_nonneg k)).mp hq.le

/-- Replacing one power of enstrophy by a peak and paying for the other
two by interpolation gives a linear-in-drain bound after taking fourth roots. -/
theorem burst_cubic_peak (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 ≤ A)
    (bound : ∀ r ∈ Icc s t, viscRate (2^n) u r ≤ A) :
    (∫ r in s..t, viscRate (2^n) u r ^ 3) ≤
      A * mass Z^2 * (farDrain (2^n) u t - farDrain (2^n) u s) := by
  have sub := Icc_subset_Icc hs ht
  have cd : ContinuousOn (fun r => viscRate (2^n) u r ^ 3) (Icc 0 T) :=
    (visc_rate_cont cut).pow 3
  have d := (cd.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have p := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  rw [burst_drain_eq cut hs st ht, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on st d (p.const_mul _) fun r hr => ?_
  rw [pow_succ', mul_assoc]
  exact mul_le_mul (bound r hr) (burst_moment cut data (sub hr)) (sq_nonneg _) ha

theorem burst_cubic_loss (cut : LogCut (2^n) T Z u f)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (bound : ∀ r ∈ Icc s t, viscRate (2^n) u r ≤ A) :
    (∫ r in s..t, viscRate (2^n) u r ^ 3) ≤
      A^2 * (viscLoss (2^n) u t - viscLoss (2^n) u s) := by
  have sub := Icc_subset_Icc hs ht
  have cd : ContinuousOn (fun r => viscRate (2^n) u r ^ 3) (Icc 0 T) :=
    (visc_rate_cont cut).pow 3
  have c := (cd.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have d := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  rw [visc_loss_eq cut hs st ht, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on st c (d.const_mul _) fun r hr => ?_
  rw [pow_succ]
  have nn := visc_rate_nonneg ((2:ℝ)^n) u r
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn (bound r hr) 2) nn

private theorem burst_charge {F : ℝ} (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 ≤ A)
    (bound : ∀ r ∈ Icc s t, viscRate (2^n) u r ≤ A) (cubic : F^4 ≤
    2000000 * (∫ r in s..t, viscRate (2^n) u r ^ 3) *
      (farDrain (2^n) u t - farDrain (2^n) u s)^3) :
    F^4 ≤ 2000000 * A^2 * (viscLoss (2^n) u t - viscLoss (2^n) u s) *
      (farDrain (2^n) u t - farDrain (2^n) u s)^3 ∧
    F^4 ≤ 2000000 * A * mass Z^2 * (farDrain (2^n) u t - farDrain (2^n) u s)^4 := by
  have drain := sub_nonneg.mpr (drain_mono cut hs st ht)
  constructor
  · refine cubic.trans ?_
    have loss := burst_cubic_loss cut hs st ht bound
    rw [mul_assoc (2000000 : ℝ) (A^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left loss (by norm_num))
      (pow_nonneg drain _)
  · refine cubic.trans ?_
    have peak := burst_cubic_peak cut data hs st ht ha bound
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left peak
      (by norm_num : (0:ℝ) ≤ 2000000)) (pow_nonneg drain 3)).trans_eq ?_
    ring

theorem burst_work (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 ≤ A)
    (bound : ∀ r ∈ Icc s t, viscRate (2^n) u r ≤ A) (w : RefGrid → ℝ)
    (hw : BandWeight w) (cap : ∀ q, w q ≤ frequency q) (hh : 0 ≤ h) (η : ℝ) :
    (jumpWork (2^n) u w h η t - jumpWork (2^n) u w h η s)^4 ≤
    2000000 * A^2 * (viscLoss (2^n) u t - viscLoss (2^n) u s) *
      (farDrain (2^n) u t - farDrain (2^n) u s)^3 :=
  (burst_charge cut data hs st ht ha bound
    (burst_cubic_work cut data hs st ht w hw cap hh η)).1

theorem burst_full_work (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 ≤ A)
    (bound : ∀ r ∈ Icc s t, viscRate (2^n) u r ≤ A) :
    (∫ r in s..t, residenceTransfer (2^n) u r)^4 ≤
    2000000 * A^2 * (viscLoss (2^n) u t - viscLoss (2^n) u s) *
      (farDrain (2^n) u t - farDrain (2^n) u s)^3 :=
  (burst_charge cut data hs st ht ha bound
    (burst_cubic_full_work cut data hs st ht)).1

theorem burst_peak_work (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 ≤ A)
    (bound : ∀ r ∈ Icc s t, viscRate (2^n) u r ≤ A) (w : RefGrid → ℝ)
    (hw : BandWeight w) (cap : ∀ q, w q ≤ frequency q) (hh : 0 ≤ h) (η : ℝ) :
    (jumpWork (2^n) u w h η t - jumpWork (2^n) u w h η s)^4 ≤
    2000000 * A * mass Z^2 * (farDrain (2^n) u t - farDrain (2^n) u s)^4 :=
  (burst_charge cut data hs st ht ha bound
    (burst_cubic_work cut data hs st ht w hw cap hh η)).2

theorem burst_peak_full_work (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 ≤ A)
    (bound : ∀ r ∈ Icc s t, viscRate (2^n) u r ≤ A) :
    (∫ r in s..t, residenceTransfer (2^n) u r)^4 ≤
    2000000 * A * mass Z^2 * (farDrain (2^n) u t - farDrain (2^n) u s)^4 :=
  (burst_charge cut data hs st ht ha bound
    (burst_cubic_full_work cut data hs st ht)).2

end PeriodicFlow
