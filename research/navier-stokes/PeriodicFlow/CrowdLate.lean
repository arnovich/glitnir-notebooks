import PeriodicFlow.CrowdCost
import PeriodicFlow.CrowdObstruction
import PeriodicFlow.CrowdSmooth

/-! No regular prefix can account for the divergence of the cumulative
cost. At the first obstruction it must accumulate in every fixed final
interval, even after any fixed logarithmic allowance. -/
namespace PeriodicFlow
open Filter MeasureTheory Set

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {s T B : ℝ}

/-- The price of removing a smooth prefix is uniform over all nonnegative
allowances and sufficiently large cutoffs. -/
theorem crowd_prefix_bound (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (hs : 0 < s) (st : s < T) (reg : LogRegular Z s) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 0 ≤ B →
      (∫ t in (0:ℝ)..T, crowdCost Z (2^n) B (u n) t) ≤ C +
        ∫ t in s..T, crowdCost Z (2^n) B (u n) t := by
  obtain ⟨L,cap⟩ := crowd_smooth (fun i => (cuts i).shorten st.le) data hs reg
  refine ⟨∫ _t in (0:ℝ)..s, L,?_⟩
  filter_upwards [cap] with n small
  intro B hb
  have early := crowd_cost_int ((cuts n).shorten st.le) hs.le B
  have full := crowd_cost_int (cuts n) (hs.trans st).le B
  have bound := intervalIntegral.integral_mono_on hs.le early intervalIntegrable_const
    (fun t mt => small t mt B hb)
  rw [← intervalIntegral.integral_interval_sub_left full early]
  linarith only [bound]

variable (absorb : FanAbsorbRule) (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) (hs : 0 < s)
include absorb rule cuts data ht fail hs

/-- Subtracting a smooth prefix preserves the logarithmic lower bound
with an arbitrary additive surplus. -/
theorem crowd_cost_late (st : s < T) (reg : LogRegular Z s) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1/2 * Real.log (n:ℝ) + K <
      ∫ t in s..T, crowdCost Z (2^n) 0 (u n) t := by
  obtain ⟨C,cap⟩ := crowd_prefix_bound cuts data hs st reg
  filter_upwards [cap,crowd_cost_lower absorb rule cuts data ht fail (K+C)] with n small high
  linarith only [small 0 le_rfl,high]

theorem crowd_excess_late (st : s < T) (reg : LogRegular Z s) (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in s..T, crowdCost Z (2^n) B (u n) t) atTop atTop := by
  obtain ⟨C,cap⟩ := crowd_prefix_bound cuts data hs st reg
  have large := crowd_cost_diverges absorb rule cuts data ht fail hb
  apply tendsto_atTop.2
  intro K
  filter_upwards [cap,large.eventually_ge_atTop (K+C)] with n small high
  linarith only [small B hb,high]

theorem crowd_first_cost (before : s < firstObstruction Z) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1/2 * Real.log (n:ℝ) + K <
      ∫ t in s..firstObstruction Z, crowdCost Z (2^n) 0 (u n) t := by
  obtain ⟨pos,last,spec⟩ := first_obstruction_spec cuts data ht fail
  exact crowd_cost_late absorb rule (fun i => (cuts i).shorten last) data pos
    (fun smooth => lt_irrefl _ ((spec _).mp smooth)) hs before ((spec _).mpr before) K

theorem crowd_first_excess (before : s < firstObstruction Z) (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in s..firstObstruction Z,
      crowdCost Z (2^n) B (u n) t) atTop atTop := by
  obtain ⟨pos,last,spec⟩ := first_obstruction_spec cuts data ht fail
  exact crowd_excess_late absorb rule (fun i => (cuts i).shorten last) data pos
    (fun smooth => lt_irrefl _ ((spec _).mp smooth)) hs before ((spec _).mpr before) hb

end PeriodicFlow
