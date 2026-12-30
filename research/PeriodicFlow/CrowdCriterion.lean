import PeriodicFlow.CrowdCalm
import PeriodicFlow.CrowdWork

/-! A bounded integrated surplus along any unbounded sequence of
cutoffs is equivalent to smooth continuation. Failure leaves an
unbounded surplus on every interval following a regular prefix. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}

theorem crowd_work_smooth (pay : CrowdPayRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..T, crowdSurplus (2^n) B (u n) t) ≤ C := by
  obtain ⟨C,hc,small⟩ := crowd_calm_of_pay pay cuts data ht reg
  refine ⟨C * (mass Z^2/2),?_⟩
  filter_upwards [small] with n bound
  let N := (2:ℝ)^n
  have v := (visc_rate_cont (cuts n)).intervalIntegrable_of_Icc (μ := volume) ht.le
  have le := intervalIntegral.integral_mono_on ht.le (crowd_surplus_int (cuts n) ht.le hb)
    (v.const_mul C) (by
      intro t mt
      let V := velocity frequency (u n t)
      obtain ⟨A,_,best⟩ := crowd_best_exists N hb V
      have nn := (fanAbs_nonneg N A V).trans_eq best
      have hp := rise_viscosity_nonneg N (u n) t
      have hi := bound t mt
      have low := mul_nonneg hc (visc_rate_nonneg N (u n) t)
      have rest : crowdResidual N B (u n) t ≤ C * viscRate N (u n) t := by
        refine max_le low ?_
        unfold V N at *
        linarith only [nn,hp,hi]
      have one := crowd_stock_one N (u n) mt.1 (by norm_num : (0:ℝ) < 1/100)
      have r : 0 ≤ crowdResidual N B (u n) t := le_max_left _ _
      exact (div_le_self (div_nonneg r (zero_le_one.trans one))
        (le_add_of_nonneg_right (Real.log_nonneg one))).trans ((div_le_self r one).trans rest))
  rw [intervalIntegral.integral_const_mul] at le
  have loss := visc_loss_bound (cuts n) data (by positivity) (right_mem_Icc.mpr ht.le)
  exact le.trans (mul_le_mul_of_nonneg_left (show viscLoss N (u n) T ≤ mass Z^2/2 by
    unfold N
    linarith only [loss]) hc)

theorem crowd_work_iff (pay : CrowdPayRule) (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (hb : 0 ≤ B) :
    LogRegular Z T ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..T, crowdSurplus (2^n) B (u n) t) ≤ C := by
  constructor
  · intro reg
    obtain ⟨C,cap⟩ := crowd_work_smooth pay cuts data ht reg hb
    exact ⟨C,cap.frequently⟩
  · rintro ⟨C,cap⟩
    by_contra fail
    obtain ⟨_,small,big⟩ := (cap.and_eventually
      ((crowd_surplus_diverges rule cuts data ht fail hb).eventually_gt_atTop C)).exists
    exact big.not_ge small

theorem crowd_work_late (pay : CrowdPayRule) (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (st : s < T) (reg : LogRegular Z s) (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in s..T, crowdSurplus (2^n) B (u n) t) atTop atTop := by
  obtain ⟨C,cap⟩ := crowd_work_smooth pay (fun n => (cuts n).shorten st.le) data hs reg hb
  apply tendsto_atTop.2
  intro K
  filter_upwards [cap,(crowd_surplus_diverges rule cuts data ht fail hb).eventually_gt_atTop (K+C)]
    with n low high
  rw [← intervalIntegral.integral_interval_sub_left
    (crowd_surplus_int (cuts n) ht.le hb)
    (crowd_surplus_int ((cuts n).shorten st.le) hs.le hb)]
  linarith only [low,high]

end PeriodicFlow
