import PeriodicFlow.TriadGrowth

/-! A common total cost for every finite output radius. Each radius
can have a different subsequence of successful Galerkin resolutions. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

theorem triad_prefix_size {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : t ∈ Icc (0:ℝ) T) (H : ℝ) :
    triadPrefix (2^n) u H t ≤ logSize u t ^ 2 * viscRate (2^n) u t := by
  refine le_trans ?_ (triad_input_energy cut ht)
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i h
    have nz : k ≠ 0 := fun eq => h.1.ne' ((ref_length_zero k).mpr eq)
    exact div_le_self (sq_nonneg _) (lattice_gap k nz)
  exact sq_nonneg _

theorem triad_cost_iff {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (rule : TriadAbsorbRule) (threshold : BurstThresholdRule) :
    LogRegular Z T ↔ ∃ C : ℝ, ∀ H : ℝ, 0 < H → ∃ᶠ n in atTop,
      (∫ t in (0:ℝ)..T, triadPrefix (2^n) (u n) H t) ≤ C := by
  constructor
  · intro reg
    obtain ⟨B,rate⟩ := tri_rate_bound cuts data ht reg
    obtain ⟨K,budget⟩ := reg.bounded data ht
    have big := (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop K
    refine ⟨max 0 B * K, fun H _ => (rate.and big).frequently.mono ?_⟩
    rintro n ⟨good,large⟩
    have bound := (budget _ large).2
    rw [gal_budget_eq data (by positivity) ht.le (cuts n)] at bound
    have point (r : ℝ) (mem : r ∈ Icc (0:ℝ) T) :
        triadPrefix (2^n) (u n) H r ≤ max 0 B * logSize (u n) r ^ 2 := by
      rw [mul_comm (max 0 B)]
      exact (triad_prefix_size (cuts n) mem H).trans
        (mul_le_mul_of_nonneg_left ((good r mem).trans (le_max_right _ _)) (sq_nonneg _))
    have test := (triad_prefix_cont (cuts n) H).intervalIntegrable_of_Icc (μ := volume) ht.le
    have cost := ((cuts n).path.vel.total.pow 2).intervalIntegrable_of_Icc (μ := volume) ht.le
    have work := intervalIntegral.integral_mono_on ht.le test (cost.const_mul (max 0 B)) point
    rw [intervalIntegral.integral_const_mul] at work
    exact work.trans (mul_le_mul_of_nonneg_left bound (le_max_left _ _))
  rintro ⟨C,pass⟩
  by_contra fail
  obtain ⟨pos,last,_⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨ℓ,above⟩ := exists_nat_gt (C / (octaveFloor/2))
  obtain ⟨H,hh,late⟩ := triad_late_packing cuts data ht fail (half_pos pos)
    (half_lt_self pos) rule threshold ℓ
  obtain ⟨n,small,high⟩ := ((pass H hh).and_eventually late).exists
  have all := (triad_prefix_cont (cuts n) H).intervalIntegrable_of_Icc (μ := volume) ht.le
  have bigger := intervalIntegral.integral_mono_interval (half_pos pos).le
    (half_lt_self pos).le last (Eventually.of_forall (triad_prefix_nonneg _ _ H)) all
  exact ((div_lt_iff₀ (half_pos octave_floor_pos)).mp above).not_ge
    (high.trans (bigger.trans small))

end PeriodicFlow
