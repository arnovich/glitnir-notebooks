import PeriodicFlow.WideGapEstimate

/-! A sequence of additive gaps may grow to infinity provided its cube
is eventually at most a fixed multiple of the squared cutoff index. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

/-- A finite-cutoff form of the endpoint estimate. It also applies when
the horizon varies with the cutoff. Here i and d are the initial
and terminal values of viscRate and F is the filtered transfer. -/
theorem wide_close {P d i F c k ε : ℝ} (pos : 0 < P) (he : 0 < ε)
    (hi : 0 ≤ i) (small : i < ε * P) (error : (P + (d-i)/2 - F)^2 ≤ c*k*P)
    (big : 4*c*k < ε^2 * P) :
    dist (F/P - d/(2*P)) 1 < ε := by
  have cmp : |P + (d-i)/2 - F| < ε/2*P := by
    rw [← abs_of_pos (show 0 < ε/2*P by positivity), ← sq_lt_sq]
    linarith only [error, mul_lt_mul_of_pos_right big pos]
  have rewrite : F/P - d/(2*P) - 1 = (F - d/2 - P)/P := by
    field_simp
  rw [Real.dist_eq,rewrite,abs_div,abs_of_pos pos,div_lt_iff₀ pos,abs_lt]
  constructor <;> linarith only [(abs_lt.mp cmp).1,(abs_lt.mp cmp).2,small,hi]

variable {T C : ℝ} {h : ℕ → ℝ} {Z : Spectrum} {u f : ℕ → ℝ → Spectrum}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

/-- At every failed horizon, subtracting the terminal enstrophy correction
leaves a ratio with limit exactly one. -/
theorem wide_gap_expansion (fail : ¬ LogRegular Z T)
    (gap : ∀ᶠ n in atTop, 1 ≤ h n ∧ h n ^ 3 ≤ C * (n:ℝ)^2) :
    Tendsto (fun n => farWork (2^n) (u n) (h n) T / farDrain (2^n) (u n) T -
      viscRate (2^n) (u n) T / (2 * farDrain (2^n) (u n) T)) atTop (nhds 1) := by
  let c := 5000 * mass Z^4
  let i := mass (velocity frequency Z)^2
  have ci : 0 ≤ i := sq_nonneg _
  have cc : 0 ≤ c := by unfold c; positivity
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [gap, eventually_ge_atTop (1:ℕ),
    far_drain_obstruction cuts data ht fail (i/ε),
    far_drain_obstruction cuts data ht fail (4*c*C/ε^2)] with n mem one low high
  have unit : (1:ℝ) ≤ n := by exact_mod_cast one
  rw [div_mul_eq_mul_div,div_lt_iff₀ he,mul_comm _ ε] at low
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm _ (ε^2)] at high
  let P := farDrain (2^n) (u n) T
  have small : i < ε * P :=
    (le_mul_of_one_le_right ci (one_le_pow₀ unit)).trans_lt low
  have pos : 0 < P := pos_of_mul_pos_right (ci.trans_lt small) he.le
  apply wide_close pos he (visc_rate_nonneg _ _ _)
    ((transit_initial (cuts n) data).trans_lt small)
    (wide_error (cuts n) data ht.le mem.1)
  change 4*c*h n^3 < ε^2*P
  linarith only [mul_le_mul_of_nonneg_left mem.2 (show 0 ≤ 4*c by positivity),high]

omit cuts data ht in
theorem wide_sqrt_gap :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.sqrt n ∧ Real.sqrt n ^ 3 ≤ 1 * (n:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlo : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hi
  refine ⟨hlo,?_⟩
  have hhi : Real.sqrt n ≤ n := by
    simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ n by positivity)] using
      Real.sqrt_le_sqrt (le_self_pow₀ hi (by decide : (2:ℕ) ≠ 0))
  rw [pow_succ,Real.sq_sqrt (by positivity),one_mul,sq]
  exact mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg n)

/-- The original square-root filter also admits the exact expansion. -/
theorem transfer_fraction_expansion (fail : ¬ LogRegular Z T) :
    Tendsto (fun n => transferFraction u T n - viscRate (2^n) (u n) T /
      (2 * farDrain (2^n) (u n) T)) atTop (nhds 1) :=
  wide_gap_expansion cuts data ht fail wide_sqrt_gap

/-- The gap may diverge at any rate on the smooth branch. -/
theorem wide_gap_regular (reg : LogRegular Z T) (hi : Tendsto h atTop atTop) :
    Tendsto (fun n => farWork (2^n) (u n) (h n) T / farDrain (2^n) (u n) T)
      atTop (nhds 0) := by
  obtain ⟨B,hB⟩ := early_gap_regular cuts data ht reg
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [hB,hi.eventually (eventually_gt_atTop (0:ℝ)),
    hi.eventually (eventually_gt_atTop (B/ε))] with n cap hh large
  let P := farDrain (2^n) (u n) T
  have nonneg : 0 ≤ P := far_drain_nonneg _ _ ht.le
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg nonneg]
  rcases nonneg.eq_or_lt with zero | hp
  · rw [← zero,div_zero]
    exact he
  have upper : carrierCost (2^n) (u n) (h n) T ≤ B*P := by
    have a := (((carrier_cont (cuts n) (h n)).mul (twice_visc_cont (cuts n))).intervalIntegrable_of_Icc
      (μ := volume) ht.le)
    have b := (twice_visc_cont (cuts n)).intervalIntegrable_of_Icc (μ := volume) ht.le
    have le := intervalIntegral.integral_mono_on ht.le a (b.const_mul B) fun r hr =>
      mul_le_mul_of_nonneg_right ((carrier_size (cuts n) hr (h n)).trans (cap r hr))
        (rise_viscosity_nonneg _ _ _)
    rw [intervalIntegral.integral_const_mul] at le
    exact le
  have lower : |farWork (2^n) (u n) (h n) T| ≤
      farWork (2^n) (u n) (h n) T + 2 * backwardWork (2^n) (u n) (h n) T := by
    rw [reverse_split (cuts n) ht.le (h n)]
    have pos : 0 ≤ forwardWork (2^n) (u n) (h n) T := direction_nonneg _ _ _ _ ht.le
    have neg : 0 ≤ backwardWork (2^n) (u n) (h n) T := direction_nonneg _ _ _ _ ht.le
    exact abs_le.mpr ⟨by linarith only [pos],by linarith only [neg]⟩
  apply (div_lt_iff₀ hp).mpr
  apply (mul_lt_mul_iff_right₀ (show 0 < 2*h n by positivity)).mp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 2*h n)
    _ ≤ _ := carrier_work (cuts n) data (right_mem_Icc.mpr ht.le) hh.le
    _ ≤ _ := upper
    _ < (2*h n*ε)*P :=
      mul_lt_mul_of_pos_right (by linarith only [(div_lt_iff₀ he).mp large,mul_pos hh he]) hp
    _ = _ := mul_assoc _ _ _

omit cuts data ht in
theorem wide_two_thirds :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ) ^ ((2:ℝ)/3) ∧
      ((n:ℝ) ^ ((2:ℝ)/3)) ^ 3 ≤ 1 * (n:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.one_le_rpow hi (by norm_num),?_⟩
  rw [← Real.rpow_mul_natCast (by positivity),show ((2:ℝ)/3)*(↑(3:ℕ):ℝ) = 2 by norm_num,
    Real.rpow_two,one_mul]

omit cuts data ht in
theorem wide_two_thirds_limit :
    Tendsto (fun n : ℕ => (n:ℝ) ^ ((2:ℝ)/3)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop

end PeriodicFlow
