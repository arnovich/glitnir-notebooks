import Mathlib.Analysis.PSeries
import PeriodicFlow.TransferFraction

/-! Dissipation and terminal enstrophy at almost every horizon.
For one fixed datum the exceptional set is independent of the chosen paths.
We use countably many integer horizons, then restrict and identify solutions
at each smaller positive time by finite-cutoff uniqueness. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}

/-- Tonelli for nonnegative functions with a summable family of integrals. -/
private theorem terminal_tonelli {μ : Measure ℝ} {F : ℕ → ℝ → ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hn : ∀ i r, 0 ≤ F i r)
    (hs : Summable fun i => ∫ r, F i r ∂μ) :
    ∀ᵐ r ∂μ, Summable (fun i => F i r) := by
  have meas : ∀ i, AEMeasurable (fun r => ENNReal.ofReal (F i r)) μ :=
    fun i => (hi i).aemeasurable.ennreal_ofReal
  have finite : (∫⁻ r, ∑' i, ENNReal.ofReal (F i r) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum meas]
    have eq (i : ℕ) : (∫⁻ r, ENNReal.ofReal (F i r) ∂μ) =
        ENNReal.ofReal (∫ r, F i r ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hn i))).symm
    rw [funext eq, ← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum meas) finite] with r h
  have sum := ENNReal.summable_toReal h.ne
  simpa only [ENNReal.toReal_ofReal (hn _ r)] using sum

/-- On any common finite interval, the energy inequality makes the scaled
terminal enstrophies summable almost everywhere. The n = 0 term is zero. -/
theorem terminal_enstrophy_slab (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 ≤ T) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 T),
      Summable (fun n => viscRate (2^n) (u n) r / (n:ℝ)^2) := by
  let μ := volume.restrict (Ioc 0 T)
  let F (i : ℕ) (r : ℝ) := viscRate (2^i) (u i) r / (i:ℝ)^2
  have hi (i : ℕ) : Integrable (F i) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      ((visc_rate_cont (cuts i)).intervalIntegrable_of_Icc (μ := volume) ht)).div_const _
  have hn (i : ℕ) (r : ℝ) : 0 ≤ F i r :=
    div_nonneg (visc_rate_nonneg _ _ _) (sq_nonneg _)
  apply terminal_tonelli hi hn
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg (hn i)) ?_
    ((Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).mul_left (mass Z^2/2))
  intro i
  have bound : viscLoss (2^i) (u i) T ≤ mass Z^2/2 := by
    linarith only [visc_loss_bound (cuts i) data (by positivity) (right_mem_Icc.mpr ht)]
  rw [viscLoss, intervalIntegral.integral_of_le ht] at bound
  unfold F
  rw [integral_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right bound (sq_nonneg _)

/-- The same null set works for all exact cutoff trajectories from Z. -/
theorem terminal_enstrophy_summable_ae (data : PhysicalData Z) :
    ∀ᵐ T : ℝ ∂volume, 0 < T →
      ∀ u f : ℕ → ℝ → Spectrum, (∀ n, LogCut (2^n) T Z (u n) (f n)) →
      Summable (fun n => viscRate (2^n) (u n) T / (n:ℝ)^2) := by
  have slabs : ∀ᵐ T : ℝ ∂volume, ∀ m : ℕ, T ∈ Ioc (0:ℝ) (m:ℝ) →
      ∀ u f : ℕ → ℝ → Spectrum, (∀ n, LogCut (2^n) T Z (u n) (f n)) →
      Summable (fun n => viscRate (2^n) (u n) T / (n:ℝ)^2) := by
    refine ae_all_iff.mpr fun m => ?_
    have exists_cuts (i : ℕ) : ∃ v g, LogCut (2^i) m Z v g :=
      log_exists data (by positivity) (by positivity)
    choose v g hv using exists_cuts
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      (terminal_enstrophy_slab hv data (Nat.cast_nonneg _))] with t good
    intro mem u f cuts
    refine (good mem).congr fun n => ?_
    have eq := ((hv n).shorten mem.2).unique (cuts n) (by positivity)
    unfold viscRate
    rw [eq (right_mem_Icc.mpr mem.1.le)]
  filter_upwards [slabs] with t all
  intro ht
  obtain ⟨m,hm⟩ := exists_nat_gt t
  exact all m ⟨ht,hm.le⟩

theorem terminal_enstrophy_ae (data : PhysicalData Z) :
    ∀ᵐ T : ℝ ∂volume, 0 < T →
      ∀ u f : ℕ → ℝ → Spectrum, (∀ n, LogCut (2^n) T Z (u n) (f n)) →
      Tendsto (fun n => viscRate (2^n) (u n) T / (n:ℝ)^2) atTop (nhds 0) := by
  filter_upwards [terminal_enstrophy_summable_ae data] with t good
  exact fun ht u f cuts => (good ht u f cuts).tendsto_atTop_zero

/-- A sufficient condition even at an individual failed horizon. The cutoff
is 2^n, so the cap is quadratic in the logarithm of the cutoff. -/
theorem terminal_ratio_of_quadratic (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    (cap : ∃ C : ℝ, ∀ᶠ n in atTop, viscRate (2^n) (u n) T ≤ C * (n:ℝ)^2) :
    Tendsto (fun n => viscRate (2^n) (u n) T / (2 * farDrain (2^n) (u n) T))
      atTop (nhds 0) := by
  obtain ⟨C, bound⟩ := cap
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [bound, far_drain_obstruction cuts data ht fail (C / (2*ε)),
    far_drain_obstruction cuts data ht fail 0] with n small big pos
  rw [zero_mul] at pos
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at big
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (visc_rate_nonneg _ _ _) (by positivity)), div_lt_iff₀ (by positivity)]
  linarith only [big, small]

theorem terminal_ratio_ae (data : PhysicalData Z) :
    ∀ᵐ T : ℝ ∂volume, 0 < T → ¬ LogRegular Z T →
      ∀ u f : ℕ → ℝ → Spectrum, (∀ n, LogCut (2^n) T Z (u n) (f n)) →
      Tendsto (fun n => viscRate (2^n) (u n) T / (2 * farDrain (2^n) (u n) T))
        atTop (nhds 0) := by
  filter_upwards [terminal_enstrophy_ae data] with t good
  intro ht fail u f cuts
  apply terminal_ratio_of_quadratic cuts data ht fail
  refine ⟨1, ?_⟩
  filter_upwards [(good ht u f cuts).eventually (gt_mem_nhds zero_lt_one),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0:ℝ)] with n small pos
  exact ((div_lt_iff₀ (sq_pos_of_pos pos)).mp small).le

end PeriodicFlow
