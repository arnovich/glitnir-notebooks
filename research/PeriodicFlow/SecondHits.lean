import PeriodicFlow.MomentObstruction
import PeriodicFlow.SecondSlope

/-! On failure of continuation, the budget at each sufficiently large
cutoff reaches a prescribed linear level. The next finer trajectory
still has a positive budget increment to earn at that time. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

private theorem second_hit_time {Z : Spectrum} {T N y : ℝ} {z g : ℝ → Spectrum}
    (cut : LogCut N T Z z g) (ht : 0 ≤ T) (hy : 0 ≤ y) :
    ∃ t ∈ Icc (0:ℝ) T, y ≤ logBudget z T → logBudget z t = y := by
  by_cases reach : y ≤ logBudget z T
  · have cont : ContinuousOn (logBudget z) (Icc 0 T) := by
      have prim := intervalIntegral.continuousOn_primitive_interval'
        ((cut.path.vel.total.pow 2).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
      rw [uIcc_of_le ht] at prim
      exact prim
    obtain ⟨t,mem,hit⟩ := intermediate_value_Icc ht cont
      (show y ∈ Icc (logBudget z 0) (logBudget z T) from
        ⟨by simpa [logBudget] using hy, reach⟩)
    exact ⟨t,mem,fun _ => hit⟩
  exact ⟨0,left_mem_Icc.mpr ht,fun h => (reach h).elim⟩

private theorem second_hit_order {Z : Spectrum} {T N s t : ℝ} {z g : ℝ → Spectrum}
    (cut : LogCut N T Z z g) (hs : s ∈ Icc (0:ℝ) T) (ht : 0 ≤ t)
    (gain : logBudget z s < logBudget z t) : s ≤ t := by
  by_contra! h
  exact gain.not_ge (intervalIntegral.integral_mono_interval le_rfl ht h.le
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (((cut.shorten hs.2).path.vel.total.pow 2).intervalIntegrable_of_Icc hs.1))

/-- For each sufficiently large i, the trajectory at level i+1 gains
at least a between the hits for i and i+1. No budget ordering across
cutoffs is assumed. -/
theorem second_hits {Z : Spectrum} {T a : ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (ha : 0 < a) (small : a < 8 * Real.log 2) :
    ∃ t : ℕ → ℝ, ∀ᶠ i : ℕ in atTop, t i ∈ Icc (0:ℝ) T ∧ t i ≤ t (i+1) ∧ t (i+1) ≤ T ∧
      a ≤ logBudget (z (i+1)) (t (i+1)) - logBudget (z (i+1)) (t i) := by
  obtain ⟨b,ab,hb⟩ := exists_between small
  have pos := ha.trans ab
  let R := mass (velocity frequency Z) + 1
  have hr : 0 < R := add_pos_of_nonneg_of_pos (mass_nonneg _) zero_lt_one
  have cap : mass (velocity frequency Z) ≤ R := le_add_of_nonneg_right zero_le_one
  obtain ⟨n,tail⟩ := eventually_atTop.mp (second_eventual hr ha ab hb)
  choose t inside hit using fun i => second_hit_time (cuts i) ht.le
    (show 0 ≤ b*(i:ℝ) by positivity)
  have reached (i : ℕ) (hi : n ≤ i) : logBudget (z i) (t i) = b*i := by
    obtain ⟨large,below,_⟩ := tail i hi
    have big : R ≤ (1+2*((i:ℝ)+1))*R := by
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    have hn : (0:ℝ) < 2^i := by positivity
    have bound := second_obstruction data ht hn (hr.trans_le big) (cap.trans big) large fail
    rw [gal_budget_eq data hn ht.le (cuts i)] at bound
    exact hit i (below.le.trans bound)
  refine ⟨t, ?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨large,below,p,hp,young⟩ := tail i hi
  let low := (cuts i).shorten (inside i).2
  let high := (cuts (i+1)).shorten (inside i).2
  have nested : (2:ℝ)^i ≤ 2^(i+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
  have paid := compare_moment low high data (inside i).1 (by positivity) nested hr cap
    (by positivity : 0 < (i:ℝ)+1) large ((reached i hi).trans_lt below)
  have gap := (lt_div_iff₀' (by positivity : 0 < (1+2*((i:ℝ)+1))*((i:ℝ)+1))).mpr paid
  have step := band_square_step low high (inside i).1 hp
  rw [reached i hi, ← mul_assoc (2*p+1) b] at step
  have upper : logBudget (z (i+1)) (t i) ≤ b*((i:ℝ)+1)-a := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*p)
    exact (step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left gap.le
      (by positivity : 0 ≤ (2*p)*(2*p+1))))).trans young
  have next := reached (i+1) (hi.trans (Nat.le_succ _))
  rw [Nat.cast_succ] at next
  have gain : a ≤ logBudget (z (i+1)) (t (i+1)) - logBudget (z (i+1)) (t i) := by
    linarith only [upper, next]
  exact ⟨inside i, second_hit_order (cuts (i+1)) (inside i) (inside (i+1)).1
    (sub_pos.mp (ha.trans_le gain)), (inside (i+1)).2, gain⟩

end PeriodicFlow
