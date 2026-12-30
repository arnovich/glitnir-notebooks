import PeriodicFlow.TriadCost
import PeriodicFlow.TriadTail

/-! Compare a computation with a fixed input radius against all
retained inputs, using positivity and a uniform energy remainder. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

theorem triad_observed_le {N H : ℝ} (u : ℝ → Spectrum) (le : H ≤ N) (t : ℝ) :
    triadPrefix H u H t ≤ triadPrefix N u H t := by
  have sub : (log_finite H).toFinset ⊆ (log_finite N).toFinset := by
    intro k hk
    have low : frequency k ≤ H := (log_finite _).mem_toFinset.mp hk
    exact (log_finite _).mem_toFinset.mpr (low.trans le)
  unfold triadPrefix
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
  · refine Finset.sum_le_sum fun k _ => ?_
    split
    · refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (triad_input_nonneg _ _ _) ?_ 2)
        (frequency_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg sub fun q _ _ =>
        mul_nonneg (mul_nonneg (triad_altitude_nonneg _ _) (norm_nonneg _)) (norm_nonneg _)
    exact le_rfl
  intro k _ _
  split
  · exact div_nonneg (sq_nonneg _) (frequency_nonneg _)
  exact le_rfl

theorem triad_tail_cost {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T K H : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : 0 < T)
    (hk : 0 < K) (kh : K ≤ H) (hn : H ≤ (2:ℝ)^n) :
    (∫ t in (0:ℝ)..T, triadPrefix (2^n) u K t) ≤
      (∫ t in (0:ℝ)..T, triadPrefix H u H t) + triadWeight K * mass Z^4 / H := by
  let c := triadWeight K * mass Z^2 / H
  have hw := triad_weight_nonneg K
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hw (sq_nonneg _)) (hk.trans_le kh).le
  have full := (triad_prefix_cont cut K).intervalIntegrable_of_Icc (μ := volume) ht.le
  have part := (triad_prefix_cont_at cut H H).intervalIntegrable_of_Icc (μ := volume) ht.le
  have cost := (visc_rate_cont cut).intervalIntegrable_of_Icc (μ := volume) ht.le
  have work := intervalIntegral.integral_mono_on ht.le full
    (part.add (cost.const_mul (2*c)))
    (fun _ mem => triad_prefix_tail_linear cut data mem hk kh hn)
  rw [intervalIntegral.integral_add part (cost.const_mul (2*c)),
    intervalIntegral.integral_const_mul] at work
  refine work.trans (add_le_add le_rfl ?_)
  change 2*c*viscLoss (2^n) u T ≤ _
  have loss := visc_loss_bound cut data (by positivity) (right_mem_Icc.mpr ht.le)
  calc
    _ ≤ c * mass Z^2 := by linarith only [mul_le_mul_of_nonneg_left loss hc]
    _ = _ := by unfold c; ring

theorem triad_finite_iff {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (rule : TriadAbsorbRule) (threshold : BurstThresholdRule) :
    LogRegular Z T ↔ ∃ C : ℝ, ∀ B : ℝ, ∃ H : ℝ, B ≤ H ∧ 0 < H ∧ ∃ᶠ n in atTop,
      (∫ t in (0:ℝ)..T, triadPrefix H (u n) H t) ≤ C := by
  have large (H : ℝ) : ∀ᶠ n : ℕ in atTop, H ≤ (2:ℝ)^n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop H)
  rw [triad_cost_iff cuts data ht rule threshold]
  constructor
  · rintro ⟨C,pass⟩
    refine ⟨C,fun B => ?_⟩
    let H := max 1 B
    have pos : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨H,le_max_right _ _,pos,((pass H pos).and_eventually (large H)).mono ?_⟩
    rintro n ⟨bound,hn⟩
    exact (intervalIntegral.integral_mono_on ht.le
      ((triad_prefix_cont_at (cuts n) H H).intervalIntegrable_of_Icc ht.le)
      ((triad_prefix_cont (cuts n) H).intervalIntegrable_of_Icc ht.le)
      (fun r _ => triad_observed_le _ hn r)).trans bound
  rintro ⟨C,pass⟩
  refine ⟨C+1,fun K hk => ?_⟩
  obtain ⟨H,big,pos,often⟩ := pass (max K (triadWeight K * mass Z^4))
  have rem : triadWeight K * mass Z^4 / H ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (le_max_right _ _).trans big
  refine (often.and_eventually (large H)).mono ?_
  rintro n ⟨bound,hn⟩
  exact (triad_tail_cost (cuts n) data ht hk ((le_max_left _ _).trans big) hn).trans
    (add_le_add bound rem)

end PeriodicFlow
