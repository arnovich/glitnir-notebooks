import PeriodicFlow.SignedSublog
import PeriodicFlow.TriadAggregate
import PeriodicFlow.TriadComparable

/-! The projection loss and the signed reverse flow add. A dangerous
prefix must cover both before it pays the logarithmic stopping cost. -/
namespace PeriodicFlow
open Filter Set MeasureTheory
open scoped Topology

private theorem reverse_charge (x : ℝ) : x + 2 * max 0 (-x) = |x| := by
  rcases le_total 0 x with pos|neg
  · rw [abs_of_nonneg pos,max_eq_left (neg_nonpos.mpr pos),mul_zero,add_zero]
  rw [abs_of_nonpos neg,max_eq_right (neg_nonneg.mpr neg)]
  ring

private theorem pair_charge (rule : TriadComparableRule) {v : Spectrum} (phys : PhysicalData v)
    (K : ℝ) (k q : RefGrid) :
    let x := (signedWeight K k - signedWeight K q) * triExchange v k q
    x + triadFraction k q / 32 * triadCapacity K v k q + 2 * max 0 (-x) ≤
      triadCapacity K v k q := by
  dsimp only
  rw [add_right_comm,reverse_charge]
  by_cases same : signedWeight K k = signedWeight K q
  · simp [triad_capacity_zero same,same]
  obtain ⟨pos,one,comp⟩ := triad_fraction_spec k q
  rw [triadCapacity,ite_eq_right same]
  linarith only [triad_comparable_bound rule phys K k q pos one comp]

theorem triad_aggregate_bound (rule : TriadComparableRule) {v : Spectrum} (phys : PhysicalData v)
    (H K : ℝ) :
    signedExchange H K v + triadPenalty H K v + 2 * triadReverse H K v ≤ triadTotal H K v := by
  unfold signedExchange triadPenalty triadReverse triadTotal
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun q _ => pair_charge rule phys K k q

theorem triad_aggregate_discount (rule : TriadComparableRule) {v : Spectrum} (phys : PhysicalData v)
    (H K : ℝ) {δ : ℝ} (pos : 0 ≤ δ) (one : δ ≤ 1) :
    signedExchange H K v + δ/32 * triadComparableMass H K δ v + 2 * triadReverse H K v ≤
      triadTotal H K v := by
  linarith only [triad_aggregate_bound rule phys H K,triad_penalty_lower H K v pos one]

theorem triad_aggregate_input (rule : TriadComparableRule)
    {t : ℝ} {u : ℝ → Spectrum} (phys : PhysicalData (velocity frequency (u t))) (H : ℝ) :
    signedInput H (H/4) u t ≤ triadAggregate H u t := by
  unfold signedInput triadAggregate
  dsimp only
  linarith only [triad_aggregate_bound rule phys H (H/4)]

variable {Z : Spectrum} {T H : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem triad_aggregate_log (fail : ¬ LogRegular Z T) (rule : LogPackRule)
    (comp : TriadComparableRule) (hh : 0 < H) :
    ∀ᶠ n in atTop, ∃ r ∈ Icc (0:ℝ) T, Real.log (H/2) ≤
      packStart (mass (velocity frequency Z)^2) + 500 * (∫ t in (0:ℝ)..r, triadAggregate H (u n) t) := by
  filter_upwards [signed_stopped_log cuts data ht fail rule hh] with n peak
  obtain ⟨r,m,large⟩ := peak
  have sub : Icc (0:ℝ) r ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl m.2
  have bound := intervalIntegral.integral_mono_on (μ := volume) m.1
    (((signed_input_cont (cuts n) H (H/4)).mono sub).intervalIntegrable_of_Icc m.1)
    (((triad_aggregate_cont (cuts n) H).mono sub).intervalIntegrable_of_Icc m.1)
    (fun t mem => triad_aggregate_input comp ((cuts n).physical data (by positivity) t (sub mem)) H)
  exact ⟨r,m,by linarith only [large,bound]⟩

variable {v : ℝ → Wind}
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include slabs

theorem triad_aggregate_pass (rule : LogPackRule) (absorb : TriadAbsorbRule)
    (comp : TriadComparableRule) (hh : 1 ≤ H)
    (pass : ∃ᶠ n in atTop, ∀ r ∈ Icc (0:ℝ) T, packStart (mass (velocity frequency Z)^2) +
      500 * (∫ t in (0:ℝ)..r, triadAggregate H (u n) t) < Real.log (H/2)) :
    LogRegular Z T ∧ Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) := by
  suffices reg : LogRegular Z T from ⟨reg,(signed_sublog_iff data ht slabs rule absorb).mp reg⟩
  by_contra fail
  obtain ⟨n,small,r,m,large⟩ := (pass.and_eventually
    (triad_aggregate_log cuts data ht fail rule comp (zero_lt_one.trans_le hh))).exists
  exact (small r m).not_ge large

end PeriodicFlow
