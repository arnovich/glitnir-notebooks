import PeriodicFlow.CrowdCharge
import PeriodicFlow.CrowdExcess
import PeriodicFlow.CrowdGrowth

/-! Any collection covering the transfer has a large cumulative cost.
Its excess over every fixed logarithmic allowance must diverge as well. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T δ B : ℝ}
variable (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hd : 0 < δ)

include cuts data ht fail hd

/-- The uniform energy budget pays for any fixed coefficient of enstrophy.
The remaining integrable term has to grow beyond every constant. -/
theorem crowd_unpaid {C : ℝ} (hc : 0 ≤ C) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ → ℝ, IntervalIntegrable G volume 0 T →
      (∀ t ∈ Icc (0:ℝ) T, δ * crowdSecond δ (2^n) (u n) t ≤
        C * viscRate (2^n) (u n) t + 4*G t) →
      K < ∫ t in (0:ℝ)..T, G t := by
  filter_upwards [(crowd_second_diverges cuts data ht fail hd).eventually_gt_atTop
    ((C * (mass Z^2/2) + 4*K)/δ)] with n high
  intro G int bound
  have v := (visc_rate_cont (cuts n)).intervalIntegrable_of_Icc (μ := volume) ht.le
  have i := (crowd_second_change (cuts n) ht.le hd).1
  have le := intervalIntegral.integral_mono_on ht.le (i.const_mul δ)
    ((v.const_mul C).add (int.const_mul 4)) bound
  rw [intervalIntegral.integral_add (v.const_mul _) (int.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at le
  have loss := visc_loss_bound (cuts n) data (by positivity) (right_mem_Icc.mpr ht.le)
  unfold viscLoss at loss
  have large := (div_lt_iff₀ hd).mp high
  linarith only [large,le,mul_le_mul_of_nonneg_left loss hc]

include rule

/-- The coefficient of log n is independent of the initial field. -/
theorem crowd_obstruction (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ → ℝ, IntervalIntegrable G volume 0 T →
      (∀ t ∈ Icc (0:ℝ) T, ∃ A : Fan, CrowdCovers δ (2^n) (u n) t A ∧
        crowdLoad (2^n) A (velocity frequency (u n t)) ≤ G t) →
      δ/2 * Real.log (n:ℝ) + K < ∫ t in (0:ℝ)..T, G t := by
  filter_upwards [crowd_first_growth cuts data ht fail hd (4*K/δ)] with n high
  intro G int point
  have i := (crowd_log_change (cuts n) ht.le hd).1
  have le := intervalIntegral.integral_mono_on ht.le (i.const_mul δ) (int.const_mul 4) (by
    intro t mt
    obtain ⟨A,cover,cap⟩ := point t mt
    exact (crowd_charge rule (cuts n) data mt hd cover).trans
      (mul_le_mul_of_nonneg_left cap (by norm_num)))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at le
  have big := mul_lt_mul_of_pos_right high hd
  rw [add_mul,div_mul_cancel₀ _ hd.ne'] at big
  linarith only [le,big]

/-- Even after an arbitrary fixed multiple of y² log(1+y²) outputs
has been allowed at each source, the cumulative excess must diverge. -/
theorem crowd_excess_obstruction (hb : 0 ≤ B) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ → ℝ, IntervalIntegrable G volume 0 T →
      (∀ t ∈ Icc (0:ℝ) T, ∃ A : Fan, CrowdCovers δ (2^n) (u n) t A ∧
        crowdExcess (2^n) B A (velocity frequency (u n t)) ≤ G t) →
      K < ∫ t in (0:ℝ)..T, G t := by
  let L := B/δ^2
  have hl : 0 ≤ L := by unfold L; positivity
  filter_upwards [crowd_unpaid cuts data ht fail hd
    (mul_nonneg (sq_nonneg δ) (crowd_factor_nonneg hl)) K] with n high
  intro G int point
  refine high G int fun t mt => ?_
  obtain ⟨A,cover,cap⟩ := point t mt
  apply crowd_log_charge rule (cuts n) data mt hd cover hl
    ((crowd_excess_nonneg _ _ _ _).trans cap)
  rw [show δ^2*L = B from mul_div_cancel₀ B (by positivity : δ^2 ≠ 0)]
  exact (crowd_load_excess _ _ _ _ _).trans (add_le_add le_rfl cap)

omit fail in
/-- The selection may depend on the state, time and cutoff. Only the
upper bound on the weighted excess needs to be integrable. -/
theorem crowd_regular (hb : 0 ≤ B) (K : ℝ)
    (often : ∃ᶠ n in atTop, ∃ G : ℝ → ℝ, IntervalIntegrable G volume 0 T ∧
      (∀ t ∈ Icc (0:ℝ) T, ∃ A : Fan, CrowdCovers δ (2^n) (u n) t A ∧
        crowdExcess (2^n) B A (velocity frequency (u n t)) ≤ G t) ∧
      (∫ t in (0:ℝ)..T, G t) ≤ K) : LogRegular Z T := by
  by_contra bad
  obtain ⟨n,⟨G,int,dom,bound⟩,high⟩ := (often.and_eventually
    (crowd_excess_obstruction rule cuts data ht bad hd hb K)).exists
  exact (high G int dom).not_ge bound

end PeriodicFlow
