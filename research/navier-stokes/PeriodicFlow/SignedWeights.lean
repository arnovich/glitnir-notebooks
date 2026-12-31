import PeriodicFlow.TriExchange

/-! A continuous radial taper preserves the critical weight through K
and vanishes above 2K. Pair the ordered exchanges before estimating
them, even for an observation shorter than the full cutoff. -/
noncomputable section
namespace PeriodicFlow
open Set

def signedWeight (K : ℝ) (k : RefGrid) :=
  max 0 (min (frequency k) (2*K-frequency k))

def signedExchange (N K : ℝ) (v : Spectrum) :=
  ∑ k ∈ (log_finite N).toFinset, ∑ q ∈ (log_finite N).toFinset,
    (signedWeight K k - signedWeight K q) * triExchange v k q

variable {N K T t : ℝ} {Z v : Spectrum} {u f : ℝ → Spectrum} {k q : RefGrid}

theorem signed_weight_nonneg (K : ℝ) (k : RefGrid) : 0 ≤ signedWeight K k :=
  le_max_left _ _

theorem signed_weight_le (K : ℝ) (k : RefGrid) : signedWeight K k ≤ frequency k :=
  max_le (frequency_nonneg _) (min_le_left _ _)

theorem signed_weight_low (h : frequency k ≤ K) : signedWeight K k = frequency k := by
  rw [signedWeight,min_eq_left (by linarith only [h]),max_eq_right (frequency_nonneg k)]

theorem signed_weight_high (h : 2*K ≤ frequency k) : signedWeight K k = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

theorem signed_exchange_equal (equal : frequency k = frequency q) :
    (signedWeight K k - signedWeight K q) * triExchange v k q = 0 := by
  simp [signedWeight,equal]

theorem signed_exchange_rows (phys : PhysicalData v) (N K : ℝ) :
    signedExchange N K v = 2 * ∑ k ∈ (log_finite N).toFinset,
      ∑ q ∈ (log_finite N).toFinset, signedWeight K k * triExchange v k q := by
  let S := (log_finite N).toFinset
  have rev : (∑ k ∈ S, ∑ q ∈ S, signedWeight K q * triExchange v k q) =
      -∑ k ∈ S, ∑ q ∈ S, signedWeight K k * triExchange v k q := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
    rw [tri_swap phys q k, mul_neg]
  simp only [signedExchange,sub_mul,Finset.sum_sub_distrib]
  unfold S at rev
  rw [rev,sub_neg_eq_add,two_mul]

theorem signed_exchange (cut : LogCut N T Z u f) (data : PhysicalData Z)
    (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) T) (K : ℝ) :
    2 * triFlow N u (signedWeight K) t = signedExchange N K (velocity frequency (u t)) := by
  rw [tri_exchange cut data hn ht,← mul_assoc,show (2:ℝ) * (1/2) = 1 by norm_num,one_mul]
  rfl

end PeriodicFlow
