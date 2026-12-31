import PeriodicFlow.FanTransfer

/-! Count selected outward exchanges at each source, weighted by its kinetic
energy. Using the full carrier frequency in the Cauchy estimate gives a
viscous rate factor which is integrable over the time interval. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped Classical

/-- Kinetic energy of each source, counted once for every selected output. -/
def crowdLoad (N : ℝ) (A : Fan) (V : Spectrum) : ℝ :=
  ∑ q ∈ (log_finite N).toFinset,
    (((log_finite N).toFinset.filter fun k => A k q).card : ℝ) * ‖V q‖^2

/-- Positive enstrophy work oriented from the lower to the higher radius. -/
def crowdPositive (V : Spectrum) : Fan :=
  fun k q => frequency q < frequency k ∧ 0 < fanWork V k q

theorem crowd_load_nonneg (N : ℝ) (A : Fan) (V : Spectrum) : 0 ≤ crowdLoad N A V :=
  Finset.sum_nonneg fun _ _ => by positivity

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {t T : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)

include cut ht in
private theorem crowd_shift (k : RefGrid) :
    (∑ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
      ‖velocity frequency (velocity frequency (u t)) (k-q)‖^2) ≤ viscRate (2^n) u t := by
  let S := (log_finite ((2:ℝ)^n)).toFinset
  let W := velocity frequency (velocity frequency (u t))
  have support (p : RefGrid) (hp : p ∉ S) : W p = 0 := by
    have out : (2:ℝ)^n < frequency p :=
      lt_of_not_ge (fun bad => hp ((log_finite _).mem_toFinset.mpr bad))
    simp [W,velocity,cut.support t ht p out]
  have en := visc_rate_nonneg ((2:ℝ)^n) u t
  have energy : (∑ p ∈ S, ‖W p‖^2) ≤ Real.sqrt (viscRate (2^n) u t) ^ 2 := by
    rw [Real.sq_sqrt en]
    refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
    change ‖frequency p • velocity frequency (u t) p‖^2 = _
    rw [norm_smul,Real.norm_of_nonneg (frequency_nonneg _),mul_pow]
  exact (annulus_shift support energy (Equiv.subLeft k)).trans_eq (Real.sq_sqrt en)

include cut data ht

/-- The selected work is bounded by the palinstrophy, the viscous rate
and the actual kinetic energy carried by the sources with their multiplicities. -/
theorem crowd_rate (A : Fan) (ord : ∀ k q, A k q → frequency q ≤ frequency k) :
    (fanAbs (2^n) A (velocity frequency (u t)))^2 ≤
      4 * residenceViscosity (2^n) u t * viscRate (2^n) u t *
        crowdLoad (2^n) A (velocity frequency (u t)) := by
  let S := (log_finite ((2:ℝ)^n)).toFinset
  let V := velocity frequency (u t)
  let a := fun k q => frequency k^2 * ‖V k‖ * ‖velocity frequency V (k-q)‖
  let b := fun k q => if A k q then 2 * ‖V q‖ else 0
  have left : (∑ k ∈ S, ∑ q ∈ S, a k q ^ 2) ≤ residenceViscosity (2^n) u t * viscRate (2^n) u t := by
    rw [residenceViscosity, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (crowd_shift cut ht k) (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by unfold a V; exact le_of_eq (by ring)
  have right : (∑ k ∈ S, ∑ q ∈ S, b k q ^ 2) ≤ 4 * crowdLoad (2^n) A V := by
    rw [Finset.sum_comm, crowdLoad, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    unfold b
    simp only [ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine le_trans ?_ ((annulus_cauchy S a b left right).trans_eq (by ring))
  apply pow_le_pow_left₀ (fanAbs_nonneg _ _ _)
  unfold fanAbs
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun q _ => ?_
  unfold b
  split
  · rename_i h
    have gap : min (frequency k - frequency q) (frequency q) ≤ frequency (k-q) :=
      (min_le_left _ _).trans (sub_le_iff_le_add'.mpr (ref_length_add k q))
    refine (fan_pair (cut.physical data (by positivity) t ht) (ord k q h)).trans ?_
    have bound := mul_le_mul_of_nonneg_left gap
      (show 0 ≤ 2 * frequency k^2 * ‖V k‖ * ‖V (k-q)‖ * ‖V q‖ by positivity)
    change _ ≤ (frequency k^2 * ‖V k‖ * ‖frequency (k-q) • V (k-q)‖) * _
    rw [norm_smul,Real.norm_of_nonneg (frequency_nonneg _)]
    exact le_trans (le_of_eq (by ring)) (bound.trans_eq (by ring))
  · simp

/-- Reverse transfers can only decrease the signed rate. -/
theorem crowd_upper :
    residenceTransfer (2^n) u t ≤
      fanAbs (2^n) (crowdPositive (velocity frequency (u t))) (velocity frequency (u t)) := by
  let V := velocity frequency (u t)
  change triFlow (2^n) u (fun k => frequency k^2) t ≤ _
  rw [tri_gap cut data (by positivity) ht,fanAbs]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun q _ => ?_
  change (if frequency q^2 < frequency k^2 then fanWork V k q else 0) ≤ _
  split
  · rename_i ord
    have lt : frequency q < frequency k :=
      lt_of_not_ge fun bad => ord.not_ge (pow_le_pow_left₀ (frequency_nonneg _) bad 2)
    by_cases pos : 0 < fanWork V k q
    · rw [ite_eq_left (show crowdPositive V k q from ⟨lt,pos⟩)]
      exact le_abs_self _
    · exact (le_of_not_gt pos).trans (by split <;> positivity)
  split <;> positivity

/-- Allow arbitrary selected pairs while reserving only the omitted
positive work as a possible additional cost. -/
theorem crowd_remainder (A : Fan) :
    residenceTransfer (2^n) u t ≤ fanAbs (2^n) A (velocity frequency (u t)) +
      fanAbs (2^n) (fun k q => crowdPositive (velocity frequency (u t)) k q ∧ ¬ A k q)
        (velocity frequency (u t)) := by
  refine (crowd_upper cut data ht).trans ?_
  unfold fanAbs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases sel : A k q <;> by_cases pos : crowdPositive (velocity frequency (u t)) k q <;>
    simp [sel,pos]

end PeriodicFlow
