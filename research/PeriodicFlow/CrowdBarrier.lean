import PeriodicFlow.CrowdConcentration
import PeriodicFlow.CrowdLate
import PeriodicFlow.LogExist

/-! Simultaneous necessary conditions at the first possible obstruction.
All four conclusions apply to the same resolution. The cost counts kinetic
energy with output multiplicities and is distinct from viscous loss. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}

def CrowdBarrier (Z : Spectrum) (u : ℕ → ℝ → Spectrum) (s B H K : ℝ) (n : ℕ) : Prop :=
  let T := firstObstruction Z
  let N := (2:ℝ)^n
  1/2 * Real.log (n:ℝ) + K < (∫ t in s..T, crowdCost Z N 0 (u n) t) ∧
  K * (1 + viscLoss N (u n) T) < (∫ t in s..T, crowdCost Z N B (u n) t) ∧
  K < (∫ t in s..T, crowdSurplus N B (u n) t) ∧
  ∃ a b : ℝ, s < a ∧ a < b ∧ b < T ∧ ∀ t ∈ Icc a b, ∀ A : Fan, CrowdSparse N B A →
    let V := velocity frequency (u n t)
    99/100 * residenceViscosity N (u n) t <
      fanAbs N (fun k q => crowdDense N B H Z V k q ∧ ¬ A k q) V

/-- No fixed regular prefix can pay for the cost. The excess over
the degree allowance eventually exceeds every constant multiple of
one plus the full viscous loss up to the first possible obstruction. -/
theorem crowd_first_barrier (absorb : FanAbsorbRule) (pay : CrowdPayRule) (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (before : s < firstObstruction Z) (hb : 0 ≤ B)
    (H : ℝ) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, CrowdBarrier Z u s B H K n := by
  obtain ⟨pos,last,spec⟩ := first_obstruction_spec cuts data ht fail
  have trimmed (i : ℕ) := (cuts i).shorten last
  have bad : ¬ LogRegular Z (firstObstruction Z) :=
    fun smooth => lt_irrefl _ ((spec _).mp smooth)
  have reg := (spec _).mpr before
  have work := crowd_work_late pay rule trimmed data pos bad hs before reg hb
  have dense := crowd_dense_late absorb pay rule trimmed data pos bad hs before reg hb H
  have excess := crowd_first_excess absorb rule cuts data ht fail hs before hb
  filter_upwards [crowd_first_cost absorb rule cuts data ht fail hs before K,
    excess.eventually_gt_atTop (K*(1+mass Z^2/2)),work.eventually_gt_atTop K,dense]
      with n cost large high witness
  refine ⟨cost,lt_of_le_of_lt ?_ large,high,witness⟩
  have energy := visc_loss_bound (cuts n) data (by positivity) (show firstObstruction Z ∈
    Icc (0:ℝ) T from ⟨pos.le,last⟩)
  apply mul_le_mul_of_nonneg_left _ hk
  linarith only [energy]

/-- Such a family of exact cutoffs always exists. Its choice precedes
the time interval, frequency floor and all the numerical thresholds. -/
theorem crowd_first_data (absorb : FanAbsorbRule) (pay : CrowdPayRule) (rule : CrowdReserveRule)
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T) :
    ∃ z g : ℕ → ℝ → Spectrum, (∀ n : ℕ, LogCut (2^n) T Z (z n) (g n)) ∧
      ∀ s : ℝ, 0 < s → s < firstObstruction Z → ∀ B : ℝ, 0 ≤ B →
        ∀ H K : ℝ, 0 ≤ K → ∀ᶠ n : ℕ in atTop, CrowdBarrier Z z s B H K n := by
  choose z g cuts using fun n : ℕ =>
    log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  exact ⟨z,g,cuts,fun _ hs before _ hb H _ hk =>
    crowd_first_barrier absorb pay rule cuts data ht fail hs before hb H hk⟩

end PeriodicFlow
