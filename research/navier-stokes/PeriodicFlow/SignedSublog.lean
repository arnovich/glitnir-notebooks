import PeriodicFlow.SignedLaw

/-! Conditions on the net signed work imply boundedness and
sublogarithmic growth of the original unsigned physical observation. -/
namespace PeriodicFlow
open Filter Set
open scoped Topology

variable {Z : Spectrum} {T : ℝ} {v : ℝ → Wind} (data : PhysicalData Z) (ht : 0 < T)
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include data ht slabs

theorem signed_pass (rule : LogPackRule) (absorb : TriadAbsorbRule) {a B : ℝ}
    (low : a < 1/500)
    (cancel : ∃ᶠ H : ℝ in atTop, ∀ r ∈ Icc (0:ℝ) T,
      (∫ t in (0:ℝ)..r, signedPhysical v H t) ≤ B + a * Real.log H) :
    LogRegular Z T := by
  let A := packStart (mass (velocity frequency Z)^2) + 500*B + Real.log 2
  have pos : 0 < 1-500*a := by linarith only [low]
  obtain ⟨H,cap,hh,big⟩ := (cancel.and_eventually ((eventually_ge_atTop (1:ℝ)).and
    (Real.tendsto_log_atTop.eventually_gt_atTop (A/(1-500*a))))).exists
  have gap := (div_lt_iff₀ pos).mp big
  refine (signed_physical_iff data ht slabs rule absorb).mpr ⟨H,hh,fun r m => ?_⟩
  rw [Real.log_div (by positivity) (by norm_num)]
  unfold A at gap
  linarith only [gap,cap r m]

theorem signed_sublog_iff (rule : LogPackRule) (absorb : TriadAbsorbRule) :
    LogRegular Z T ↔ Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) := by
  constructor
  · intro reg
    obtain ⟨M,cap⟩ := (pack_physical_bound data ht slabs rule absorb).mp reg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_log_atTop.const_div_atTop M) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with H hh
      exact div_nonneg (intervalIntegral.integral_nonneg ht.le
        (fun t _ => triad_prefix_nonneg H _ H t)) (Real.log_nonneg hh)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with H hh
    exact div_le_div_of_nonneg_right (cap H hh) (Real.log_nonneg hh)
  intro lim
  apply signed_pass data ht slabs rule absorb (B := 0) (a := 1/1000) (by norm_num)
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (1:ℝ),lim.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/1000))] with H hh small
  intro r m
  rw [zero_add]
  exact (signed_physical_le data ht slabs absorb hh.le m).trans
    ((div_lt_iff₀ (Real.log_pos hh)).mp small).le

theorem signed_sublog (rule : LogPackRule) (absorb : TriadAbsorbRule)
    {a B : ℝ} (low : a < 1/500)
    (cancel : ∃ᶠ H : ℝ in atTop, ∀ r ∈ Icc (0:ℝ) T,
      (∫ t in (0:ℝ)..r, signedPhysical v H t) ≤ B + a * Real.log H) :
    (∃ M : ℝ, ∀ H : ℝ, 1 ≤ H → packCost v H 0 T ≤ M) ∧
    Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) := by
  have reg := signed_pass data ht slabs rule absorb low cancel
  exact ⟨(pack_physical_bound data ht slabs rule absorb).mp reg,
    (signed_sublog_iff data ht slabs rule absorb).mp reg⟩

theorem signed_profile_pass (rule : LogPackRule) (absorb : TriadAbsorbRule)
    {C a B : ℝ} (hc : 0 ≤ C) (rate : PackProfile Z T C)
    (ha : 0 ≤ a) (low : 1000000*C*a < 1)
    (cancel : ∃ᶠ H : ℝ in atTop, ∀ r ∈ Icc (0:ℝ) T,
      (∫ t in (0:ℝ)..r, signedPhysical v H t) ≤ B + a * packCost v H 0 T) :
    LogRegular Z T ∧ Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) := by
  suffices reg : LogRegular Z T from ⟨reg,(signed_sublog_iff data ht slabs rule absorb).mp reg⟩
  by_contra fail
  apply fail
  apply signed_pass data ht slabs rule absorb (a := 2000*C*a)
    (B := B + a*(500*C*Real.log T + 125*mass Z^4)) (by linarith only [low])
  refine (cancel.and_eventually ((eventually_ge_atTop (1:ℝ)).and
    (eventually_gt_atTop (1/T)))).mono ?_
  rintro H ⟨cap,hh,big⟩ r m
  have fit : 1/H^4 < T := by
    rw [div_lt_iff₀ (by positivity : 0 < H^4),mul_comm]
    exact (div_lt_iff₀ ht).mp (big.trans_le (le_self_pow₀ hh (by norm_num)))
  have upper := (pack_physical_profile data ht slabs fail rule absorb hc rate hh fit).2
  linarith only [cap r m,mul_le_mul_of_nonneg_left upper ha]

end PeriodicFlow
