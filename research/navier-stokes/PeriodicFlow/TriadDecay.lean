import PeriodicFlow.BurstExcess
import PeriodicFlow.RegularUpperBound
import PeriodicFlow.TriadLoad

/-! Regularity gives uniform decay of the integrated triad load at
large frequencies. One threshold works on every subinterval of the
observation horizon and every sufficiently fine cutoff. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

theorem triad_load_interval {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T B R x y : ℝ}
    (cut : LogCut (2^n) T Z u f) (hb : 0 ≤ B)
    (rate : ∀ t ∈ Icc (0:ℝ) T, viscRate (2^n) u t ≤ B)
    (hr : 0 < R) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ T) :
    R * (∫ r in x..y, triadLoad (2^n) u R r) ≤ B * logBudget u T := by
  have ht := hx.trans (xy.trans hy)
  have size : ContinuousOn (fun r => logSize u r ^ 2) (Icc 0 T) := cut.path.vel.total.pow 2
  have sub : Icc x y ⊆ Icc (0:ℝ) T := Icc_subset_Icc hx hy
  have first := ((triad_load_cont cut R).mono sub).intervalIntegrable_of_Icc (μ := volume) xy
  have second := (size.mono sub).intervalIntegrable_of_Icc (μ := volume) xy
  have point (r : ℝ) (mem : r ∈ Icc x y) :
      R * triadLoad (2^n) u R r ≤ B * logSize u r ^ 2 := by
    rw [mul_comm B]
    exact (triad_load_size cut (sub mem) hr).trans
      (mul_le_mul_of_nonneg_left (rate r (sub mem)) (sq_nonneg _))
  have work := intervalIntegral.integral_mono_on xy (first.const_mul R) (second.const_mul B) point
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at work
  exact work.trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval hx xy hy
      (Eventually.of_forall fun _ => sq_nonneg _) (size.intervalIntegrable_of_Icc ht)) hb)

theorem regular_triad_test {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ᶠ n in atTop, ∀ W : ℝ, W₀ ≤ W →
      viscRate (2^n) (u n) 0 ≤ Real.sqrt W * (octaveFloor/2) ∧
      ∀ R : ℝ, Real.sqrt W ≤ R → ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T →
        (∫ r in x..y, triadLoad (2^n) (u n) R r) < octaveFloor/2 := by
  obtain ⟨B,rate⟩ := tri_rate_bound cuts data ht reg
  obtain ⟨K,budget⟩ := reg.bounded data ht
  let M := (max 0 B * max 0 K + max 0 B + 1)/(octaveFloor/2)
  have floor := half_pos octave_floor_pos
  have hb : 0 ≤ max 0 B := le_max_left _ _
  have hk : 0 ≤ max 0 K := le_max_left _ _
  refine ⟨max 1 (M^2),le_max_left _ _,?_⟩
  filter_upwards [rate,(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop K] with n bound large
  have cap := (budget _ large).2
  rw [gal_budget_eq data (by positivity) ht.le (cuts n)] at cap
  have uniform (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) : viscRate (2^n) (u n) t ≤ max 0 B :=
    (bound t mem).trans (le_max_right _ _)
  intro W high
  obtain ⟨one,sq⟩ := max_le_iff.mp high
  have space := (div_le_iff₀ floor).mp (Real.le_sqrt_of_sq_le sq)
  constructor
  · exact (uniform _ (left_mem_Icc.mpr ht.le)).trans
      (by linarith only [space,mul_nonneg hb hk])
  intro R edge x y hx xy hy
  have hr := (Real.sqrt_pos.mpr (zero_lt_one.trans_le one)).trans_le edge
  apply lt_of_mul_lt_mul_left _ hr.le
  have pay := triad_load_interval (cuts n) hb uniform hr hx xy.le hy
  have full := mul_le_mul_of_nonneg_left (cap.trans (le_max_right (0:ℝ) K)) hb
  exact (pay.trans full).trans_lt
    (by linarith only [space,hb,mul_le_mul_of_nonneg_right edge floor.le])

end PeriodicFlow
