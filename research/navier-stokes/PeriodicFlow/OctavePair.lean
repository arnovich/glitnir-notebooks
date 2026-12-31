import PeriodicFlow.OctaveBalance

/-! Add the weights of all selected octaves before pairing the
opposite directions of each exchange. The coefficients may depend on
the solution at the time of evaluation. -/
noncomputable section
namespace PeriodicFlow
open Set

def octavePotential {ι : Type*} (I : Finset ι) (R α : ι → ℝ) (k : RefGrid) :=
  ∑ i ∈ I, α i * octaveWeight (R i) k ^ 2

variable {ι : Type*} {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (I : Finset ι) (R α : ι → ℝ)
include cut data ht

theorem octave_pair_sum : (∑ i ∈ I, α i * octaveFlow (2^n) u (R i) t) =
    ∑ k ∈ (log_finite (2^n)).toFinset,
      ∑ q ∈ (log_finite (2^n)).toFinset with octavePotential I R α q < octavePotential I R α k,
        (octavePotential I R α k - octavePotential I R α q) *
          triExchange (velocity frequency (u t)) k q := by
  rw [← tri_gap cut data (by positivity) ht (octavePotential I R α)]
  simp only [octaveFlow,triFlow,octavePotential,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

/-- Only exchanges with strictly positive transfer need to be tested.
The potential need not be monotone in radial frequency. -/
theorem octave_pair_nonpos
    (down : ∀ k ∈ (log_finite (2^n)).toFinset, ∀ q ∈ (log_finite (2^n)).toFinset,
      0 < triExchange (velocity frequency (u t)) k q →
        octavePotential I R α k ≤ octavePotential I R α q) :
    (∑ i ∈ I, α i * octaveFlow (2^n) u (R i) t) ≤ 0 := by
  rw [octave_pair_sum cut data ht I R α]
  refine Finset.sum_nonpos fun k hk => Finset.sum_nonpos fun q hq => ?_
  obtain ⟨mem,up⟩ := Finset.mem_filter.mp hq
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr up.le)
    (le_of_not_gt fun pos => up.not_ge (down k hk q mem pos))

end PeriodicFlow
