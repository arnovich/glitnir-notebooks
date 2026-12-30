import PeriodicFlow.CrowdObstruction
import PeriodicFlow.CrowdSmooth

/-! Continuation is equivalent to bounded cumulative excess along an
unbounded sequence of exact cutoffs. The same test applies to every
fixed nonnegative coefficient of the logarithmic degree allowance. -/
namespace PeriodicFlow
open Filter MeasureTheory Set

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}
    (absorb : FanAbsorbRule) (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include absorb rule cuts data ht

/-- With no free outputs, failure forces the cumulative cost above
half the logarithm of the cutoff exponent plus every fixed constant. -/
theorem crowd_cost_lower (fail : ¬ LogRegular Z T) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1/2 * Real.log (n:ℝ) + K <
      ∫ t in (0:ℝ)..T, crowdCost Z (2^n) 0 (u n) t := by
  filter_upwards [crowd_obstruction rule cuts data ht fail zero_lt_one K] with n high
  refine high _ (crowd_cost_int (cuts n) ht.le 0) fun t mt => ?_
  refine ⟨_,crowd_active_cover absorb (cuts n) data mt,?_⟩
  rw [crowdCost,crowd_excess_base]

/-- Every fixed logarithmic allowance still leaves a divergent cost. -/
theorem crowd_cost_diverges (fail : ¬ LogRegular Z T) (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..T, crowdCost Z (2^n) B (u n) t) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [crowd_excess_obstruction rule cuts data ht fail zero_lt_one hb K] with n high
  exact (high _ (crowd_cost_int (cuts n) ht.le B) fun t mt =>
    ⟨_,crowd_active_cover absorb (cuts n) data mt,le_rfl⟩).le

theorem crowd_cost_iff (hb : 0 ≤ B) :
    LogRegular Z T ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..T, crowdCost Z (2^n) B (u n) t) ≤ C := by
  constructor
  · intro reg
    obtain ⟨C,bound⟩ := crowd_smooth cuts data ht reg
    refine ⟨∫ _t in (0:ℝ)..T, C,bound.frequently.mono fun n cap => ?_⟩
    exact intervalIntegral.integral_mono_on ht.le (crowd_cost_int (cuts n) ht.le B)
      intervalIntegrable_const (fun t m => cap t m B hb)
  rintro ⟨C,often⟩
  by_contra fail
  have large := (crowd_cost_diverges absorb rule cuts data ht fail hb).eventually_gt_atTop C
  obtain ⟨n,lo,hi⟩ := (often.and_eventually large).exists
  exact hi.not_ge lo

/-- A degree bound alone suffices when it holds throughout each slab
along an unbounded sequence of cutoffs. -/
theorem crowd_degree_regular (hb : 0 ≤ B)
    (often : ∃ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
      crowdDegree (2^n) (crowdActive Z (velocity frequency (u n t))) q ≤
        B * (frequency q^2 * Real.log (1 + frequency q^2))) :
    LogRegular Z T := by
  apply (crowd_cost_iff absorb rule cuts data ht hb).mpr
  refine ⟨∫ _t in (0:ℝ)..T, (0:ℝ),often.mono fun n cap => ?_⟩
  exact intervalIntegral.integral_mono_on ht.le (crowd_cost_int (cuts n) ht.le B)
    intervalIntegrable_const (fun t m => (crowd_excess_zero _ _ _ _ (cap t m)).le)

theorem crowd_degree_obstruction (fail : ¬ LogRegular Z T) (hb : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Icc (0:ℝ) T, ∃ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
      B * (frequency q^2 * Real.log (1 + frequency q^2)) <
        crowdDegree (2^n) (crowdActive Z (velocity frequency (u n t))) q := by
  by_contra! often
  exact fail (crowd_degree_regular absorb rule cuts data ht hb often)

end PeriodicFlow
