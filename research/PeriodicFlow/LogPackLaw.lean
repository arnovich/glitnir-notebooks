import PeriodicFlow.LogPackStop
import PeriodicFlow.TriadFinite

/-! A logarithmic obstruction in the measured Fourier radius.
The radius is chosen first, then the Galerkin cutoff goes to infinity. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem pack_late_log (fail : ¬ LogRegular Z T) {U : ℝ} (hu : 0 < U)
    (before : U < firstObstruction Z) (rule : LogPackRule) (absorb : TriadAbsorbRule) :
    ∃ C : ℝ, ∀ H : ℝ, 0 < H → ∀ᶠ n in atTop,
      Real.log H / 500 - C ≤ ∫ t in U..firstObstruction Z, triadPrefix H (u n) H t := by
  obtain ⟨_,last,spec⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨B,early⟩ := tri_rate_bound (fun i => (cuts i).shorten (before.le.trans last))
    data hu ((spec U).mpr before)
  refine ⟨packStart B / 500,fun H hh => ?_⟩
  have large := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop H)
  filter_upwards [large,early,obstruction_late_peak cuts data ht fail hu before H]
    with n hn small peak
  obtain ⟨t,mem,high⟩ := peak
  have stop := pack_reach rule absorb (cuts n) data hu.le mem.1.le (mem.2.trans last)
    hh hn (by linarith only [hh,high])
  have all := (triad_prefix_cont_at ((cuts n).shorten last) H H).mono
    (Icc_subset_Icc hu.le le_rfl)
  have cost := intervalIntegral.integral_mono_interval le_rfl mem.1.le mem.2
    (Eventually.of_forall (triad_prefix_nonneg H (u n) H))
    (all.intervalIntegrable_of_Icc (μ := volume) before.le)
  linarith only [stop,cost,pack_start_mono (visc_rate_nonneg _ _ _) (small U ⟨hu.le,le_rfl⟩)]

theorem pack_observed_log (fail : ¬ LogRegular Z T) (rule : LogPackRule)
    (absorb : TriadAbsorbRule) (H : ℝ) (hh : 0 < H) :
    ∀ᶠ n in atTop, Real.log H ≤ packStart (mass (velocity frequency Z)^2) +
      500 * (∫ t in (0:ℝ)..T, triadPrefix H (u n) H t) := by
  obtain ⟨pos,last,_⟩ := first_obstruction_spec cuts data ht fail
  have high := obstruction_late_peak cuts data ht fail (half_pos pos) (half_lt_self pos) H
  have large := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop H)
  filter_upwards [high,large] with n peak hn
  obtain ⟨t,mem,big⟩ := peak
  have start := ((half_pos pos).trans mem.1).le
  have finish := mem.2.trans last
  have stop := pack_reach rule absorb (cuts n) data le_rfl start finish
    hh hn (by linarith only [hh,big])
  have all := (triad_prefix_cont_at (cuts n) H H).intervalIntegrable_of_Icc (μ := volume) ht.le
  have cost := intervalIntegral.integral_mono_interval le_rfl start finish
    (Eventually.of_forall (triad_prefix_nonneg H (u n) H)) all
  exact stop.trans (add_le_add (pack_start_mono (visc_rate_nonneg _ _ _)
    (transit_initial (cuts n) data)) (mul_le_mul_of_nonneg_left cost (by norm_num)))

/-- On a regular horizon, the same bound works at all measured radii
up to the cutoff on every sufficiently fine approximation. -/
theorem pack_regular_bound (reg : LogRegular Z T) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ H : ℝ, H ≤ (2:ℝ)^n →
      (∫ t in (0:ℝ)..T, triadPrefix H (u n) H t) ≤ C := by
  obtain ⟨B,rate⟩ := tri_rate_bound cuts data ht reg
  obtain ⟨K,budget⟩ := reg.bounded data ht
  have big := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop K
  refine ⟨max 0 B * K,?_⟩
  filter_upwards [rate,big] with n good large
  intro H hn
  have bound := (budget _ large).2
  rw [gal_budget_eq data (by positivity) ht.le (cuts n)] at bound
  have point (r : ℝ) (mem : r ∈ Icc (0:ℝ) T) :
      triadPrefix H (u n) H r ≤ max 0 B * logSize (u n) r ^ 2 := by
    rw [mul_comm (max 0 B)]
    exact (triad_observed_le _ hn r).trans ((triad_prefix_size (cuts n) mem H).trans
      (mul_le_mul_of_nonneg_left ((good r mem).trans (le_max_right _ _)) (sq_nonneg _)))
  have test := (triad_prefix_cont_at (cuts n) H H).intervalIntegrable_of_Icc (μ := volume) ht.le
  have cost := ((cuts n).path.vel.total.pow 2).intervalIntegrable_of_Icc (μ := volume) ht.le
  have work := intervalIntegral.integral_mono_on ht.le test (cost.const_mul (max 0 B)) point
  rw [intervalIntegral.integral_const_mul] at work
  exact work.trans (mul_le_mul_of_nonneg_left bound (le_max_left _ _))

theorem pack_single_iff (rule : LogPackRule) (absorb : TriadAbsorbRule) :
    LogRegular Z T ↔ ∃ H : ℝ, 0 < H ∧ ∃ᶠ n in atTop,
      packStart (mass (velocity frequency Z)^2) + 500 *
        (∫ t in (0:ℝ)..T, triadPrefix H (u n) H t) < Real.log H := by
  constructor
  · intro reg
    obtain ⟨C,bound⟩ := pack_regular_bound cuts data ht reg
    let H := Real.exp (packStart (mass (velocity frequency Z)^2) + 500*C + 1)
    have large := (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop H)
    refine ⟨H,Real.exp_pos _,(bound.and large).frequently.mono ?_⟩
    rintro n ⟨cap,hn⟩
    rw [show Real.log H = _ from Real.log_exp _]
    linarith only [cap H hn]
  rintro ⟨H,hh,pass⟩
  by_contra fail
  obtain ⟨_,small,high⟩ := (pass.and_eventually
    (pack_observed_log cuts data ht fail rule absorb H hh)).exists
  exact small.not_ge high

theorem pack_log_iff (rule : LogPackRule) (absorb : TriadAbsorbRule) :
    LogRegular Z T ↔ ∃ a : ℝ, a < 1/500 ∧ ∀ B : ℝ, ∃ H : ℝ,
      B ≤ H ∧ 0 < H ∧ ∃ᶠ n in atTop, (∫ t in (0:ℝ)..T, triadPrefix H (u n) H t) ≤ a*Real.log H := by
  constructor
  · intro reg
    obtain ⟨C,bound⟩ := pack_regular_bound cuts data ht reg
    refine ⟨1/1000,by norm_num,fun B => ?_⟩
    let H := max B (Real.exp (1000*C))
    have cap := Real.log_le_log (Real.exp_pos (1000*C)) (le_max_right B _)
    rw [Real.log_exp] at cap
    have large := (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop H)
    refine ⟨H,le_max_left _ _,(Real.exp_pos _).trans_le (le_max_right _ _),
      (bound.and large).frequently.mono ?_⟩
    rintro n ⟨good,hn⟩
    exact (good H hn).trans (by unfold H; linarith only [cap])
  rintro ⟨a,ha,pass⟩
  let c := packStart (mass (velocity frequency Z)^2)
  have margin : 0 < 1-500*a := by linarith only [ha]
  obtain ⟨H,high,hh,often⟩ := pass (Real.exp (c/(1-500*a)+1))
  have big := Real.log_le_log (Real.exp_pos _) high
  rw [Real.log_exp] at big
  have gap := (div_lt_iff₀ margin).mp (lt_of_lt_of_le (lt_add_one _) big)
  refine (pack_single_iff cuts data ht rule absorb).mpr ⟨H,hh,often.mono ?_⟩
  intro n small
  unfold c at gap
  linarith only [gap,small]

end PeriodicFlow
