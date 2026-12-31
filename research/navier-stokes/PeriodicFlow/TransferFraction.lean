import PeriodicFlow.CarrierComplete

/-! A gap for the ratio of signed high-frequency transfer to integrated palinstrophy. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {T : ℝ} {Z : Spectrum} {u f : ℕ → ℝ → Spectrum}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

/-- Lean uses zero for division by zero here, including the zero flow. -/
def transferFraction (v : ℕ → ℝ → Spectrum) (T : ℝ) (n : ℕ) : ℝ :=
  farWork (2^n) (v n) (Real.sqrt n) T / farDrain (2^n) (v n) T

/-- Smooth continuation makes the signed fraction tend to zero. -/
theorem transfer_fraction_regular (reg : LogRegular Z T) :
    Tendsto (transferFraction u T) atTop (nhds 0) := by
  obtain ⟨B,hB⟩ := early_gap_regular cuts data ht reg
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [hB,tendsto_natCast_atTop_atTop.eventually_gt_atTop ((B/ε)^2)]
    with n cap large
  let h := Real.sqrt n
  have hh : 0 < h := Real.sqrt_pos.mpr ((sq_nonneg _).trans_lt large)
  have size : B < h*ε := by
    apply (div_lt_iff₀ he).mp
    have a := Real.sqrt_lt_sqrt (sq_nonneg _) large
    rw [Real.sqrt_sq_eq_abs] at a
    exact (le_abs_self _).trans_lt a
  let P := farDrain (2^n) (u n) T
  have nonneg : 0 ≤ P := far_drain_nonneg _ _ ht.le
  rw [Real.dist_eq,sub_zero,transferFraction,abs_div,abs_of_nonneg nonneg]
  rcases nonneg.eq_or_lt with zero | hp
  · rw [← zero,div_zero]
    exact he
  have upper : carrierCost (2^n) (u n) h T ≤ B*P := by
    have a := (((carrier_cont (cuts n) h).mul (twice_visc_cont (cuts n))).intervalIntegrable_of_Icc
      (μ := volume) ht.le)
    have b := (twice_visc_cont (cuts n)).intervalIntegrable_of_Icc (μ := volume) ht.le
    have le := intervalIntegral.integral_mono_on ht.le a (b.const_mul B) fun r hr =>
      mul_le_mul_of_nonneg_right ((carrier_size (cuts n) hr h).trans (cap r hr))
        (rise_viscosity_nonneg _ _ _)
    rw [intervalIntegral.integral_const_mul] at le
    exact le
  have lower : |farWork (2^n) (u n) h T| ≤
      farWork (2^n) (u n) h T + 2 * backwardWork (2^n) (u n) h T := by
    rw [reverse_split (cuts n) ht.le h]
    have pos : 0 ≤ forwardWork (2^n) (u n) h T := direction_nonneg _ _ _ _ ht.le
    have neg : 0 ≤ backwardWork (2^n) (u n) h T := direction_nonneg _ _ _ _ ht.le
    exact abs_le.mpr ⟨by linarith only [pos],by linarith only [neg]⟩
  apply (div_lt_iff₀ hp).mpr
  apply (mul_lt_mul_iff_right₀ (show 0 < 2*h by positivity)).mp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 2*h)
    _ ≤ _ := carrier_work (cuts n) data (right_mem_Icc.mpr ht.le) hh.le
    _ ≤ _ := upper
    _ < (2*h*ε)*P := mul_lt_mul_of_pos_right (by linarith only [size,mul_pos hh he]) hp
    _ = _ := mul_assoc _ _ _

/-- Failure forces the fraction above every fixed threshold less than one. -/
theorem transfer_fraction_obstruction (fail : ¬ LogRegular Z T) {c : ℝ} (hc : c < 1) :
    ∀ᶠ n in atTop, c < transferFraction u T n := by
  filter_upwards [reverse_obstruction cuts data ht fail (sub_pos.mpr hc) 1 0,
    far_drain_obstruction cuts data ht fail 0] with n work pos
  rw [zero_mul] at pos
  have high := work (Real.sqrt n) (Real.sqrt_nonneg _) (by
    rw [Real.sq_sqrt (by positivity),one_mul])
  rw [transferFraction,reverse_split (cuts n) ht.le]
  exact (lt_div_iff₀ pos).mpr (by linarith only [high])

/-- Any one fixed threshold strictly between zero and one gives the same test. -/
theorem transfer_fraction_iff {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    LogRegular Z T ↔ ∃ᶠ n in atTop, transferFraction u T n ≤ c := by
  constructor
  · intro reg
    exact (((transfer_fraction_regular cuts data ht reg).eventually
      (gt_mem_nhds hc)).mono (fun _ small => small.le)).frequently
  · intro often
    by_contra fail
    obtain ⟨_,small,large⟩ :=
      (often.and_eventually (transfer_fraction_obstruction cuts data ht fail h1)).exists
    exact large.not_ge small

end PeriodicFlow
