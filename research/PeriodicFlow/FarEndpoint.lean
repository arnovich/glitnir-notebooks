import PeriodicFlow.FarBound

/-! A signed endpoint test on triads with growing radial separation.
The bound may be checked at arbitrarily sparse dyadic indices. -/
namespace PeriodicFlow
open Filter Set

variable {Z : Spectrum} {T : ℝ} {z g : ℕ → ℝ → Spectrum}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T)

include cuts data ht

/-- Uniform in the choice of gap, including one made after seeing the path. -/
theorem far_obstruction (fail : ¬ LogRegular Z T) (H K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h^2 ≤ H * n →
      K*(n:ℝ)^2 < farWork (2^n) (z n) h T := by
  let I := mass (velocity frequency Z)^2
  have hi : 0 ≤ I := sq_nonneg _
  have hp : 0 ≤ farPrice Z := by unfold farPrice farScale; positivity
  filter_upwards [far_drain_obstruction cuts data ht fail (2*I + 4*K + farPrice Z * H^2),
    eventually_ge_atTop (1:ℕ)] with n large big
  intro h hh gap
  have one : (1:ℝ) ≤ n := by exact_mod_cast big
  have cost := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg h) gap 2) hp
  have start := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) one) hi
  unfold I at start large
  linarith only [start,cost,large,far_upper (cuts n) data ht.le hh]

/-- A single signed integral through T on a subsequence suffices. The resulting
weighted bound holds on every window of every sufficiently fine cutoff. -/
theorem far_endpoint (h : ℕ → ℝ) (H K : ℝ)
    (gap : ∀ᶠ n : ℕ in atTop, 0 ≤ h n ∧ (h n)^2 ≤ H * n)
    (small : ∃ᶠ n : ℕ in atTop, farWork (2^n) (z n) (h n) T ≤ K*(n:ℝ)^2)
    (A : ℝ) : LogRegular Z T ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → weightedWork (2^n) (z n) A s t ≤ C := by
  have reg : LogRegular Z T := by
    by_contra fail
    obtain ⟨n,low,⟨pos,cap⟩,high⟩ :=
      (small.and_eventually (gap.and (far_obstruction cuts data ht fail H K))).exists
    exact (high (h n) pos cap).not_ge low
  exact ⟨reg, far_weighted_bound cuts data ht reg A⟩

end PeriodicFlow
