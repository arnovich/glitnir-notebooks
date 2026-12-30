import PeriodicFlow.LogPackRule
import PeriodicFlow.LogPackStock
import PeriodicFlow.LogPackTriple

/-! Localize the exact enstrophy equation at any real cutoff K.
Below the stopping level, the critical dissipation through K pays
for the entire growth rate. -/
namespace PeriodicFlow
open Set

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t K : ℝ}

theorem pack_work (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) :
    residenceTransfer (2^n) u t ^ 2 ≤ 500 * packDiss (2^n) u t *
      viscRate (2^n) u t * residenceViscosity (2^n) u t := by
  let S := (log_finite ((2:ℝ)^n)).toFinset
  let v := velocity frequency (u t)
  have phys : PhysicalData v := cut.physical data (by positivity) t ht
  have off (k : RefGrid) (hk : k ∉ S) : v k = 0 := by
    have above : (2:ℝ)^n < frequency k :=
      lt_of_not_ge (fun h => hk ((log_finite _).mem_toFinset.mpr h))
    simp [v,velocity,cut.support t ht k above]
  rw [← sq_abs]
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (pack_triple off phys.mean)
  unfold residenceTransfer
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [tri_row phys S off,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (tri_kernel phys k q) (sq_nonneg _)

theorem pack_step (rule : LogPackRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (low : 500 * viscRate (2^n) u t ≤ K) :
    2*(residenceTransfer (2^n) u t - residenceViscosity (2^n) u t) ≤
      500 * viscRate (2^n) u t * bandDiss (2^n) u (packWeight K) t := by
  obtain ⟨le,tail⟩ := pack_diss_split (2^n) u t K
  have h := rule _ _ _ _ _ _ 0 (visc_rate_nonneg _ _ _)
    (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    le (pack_work cut data ht) (by rwa [add_zero]) low
  rw [add_zero] at h
  exact h

/-- Keep enough viscosity to pay for discarding unobserved inputs. -/
theorem pack_log_step (rule : LogPackRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hk : 0 < K)
    (low : 5000*(1+viscRate (2^n) u t) ≤ K) :
    2*(residenceTransfer (2^n) u t - residenceViscosity (2^n) u t) /
        (1+viscRate (2^n) u t) + 500 * (residenceViscosity (2^n) u t / K) ≤
      500 * bandDiss (2^n) u (packWeight K) t := by
  let D := viscRate (2^n) u t
  let P := residenceViscosity (2^n) u t
  let L := bandDiss (2^n) u (packWeight K) t
  have hd : 0 ≤ D := visc_rate_nonneg _ _ _
  have hp : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  have hc : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨le,tail⟩ := pack_diss_split (2^n) u t K
  change 5000*(1+D) ≤ K at low
  let E := 500 * (P/K) * (1+D)
  have he : E ≤ P/2 := by
    have pay := mul_le_mul_of_nonneg_left (show 500*(1+D) ≤ K/2 by
      linarith only [low,hd]) (div_nonneg hp hk.le)
    have cancel := div_mul_cancel₀ P hk.ne'
    unfold E
    linarith only [pay,cancel]
  have budget : K/2 * (packDiss (2^n) u t - L) + E ≤ P := by
    change K * (packDiss (2^n) u t - L) ≤ P at tail
    linarith only [tail,he]
  have step := rule _ _ _ _ _ _ E hd hc hp le (pack_work cut data ht)
    budget (by linarith only [low,hd])
  rw [← le_sub_iff_add_le,div_le_iff₀ (by change 0 < 1+D; positivity)]
  unfold E at step
  change 2 * (_ - P) ≤ (500 * L - 500 * (P/K)) * (1+D)
  linarith only [step,hc]

end PeriodicFlow
