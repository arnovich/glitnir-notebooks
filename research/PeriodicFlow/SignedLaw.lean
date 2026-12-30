import PeriodicFlow.SignedLimit
import PeriodicFlow.SignedStop
import PeriodicFlow.LogPackPhysical

/-! A logarithmic obstruction on the actual velocity preserving all signs
in a finite sum and on each prefix. A fixed endpoint alone can miss a peak. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

private theorem prefix_cmp {F G : ℝ → ℝ} {T r : ℝ} (m : r ∈ Icc (0:ℝ) T)
    (hf : IntervalIntegrable F volume 0 T) (hg : IntervalIntegrable G volume 0 T) :
    (∫ t in (0:ℝ)..r, F t) ≤ (∫ t in (0:ℝ)..r, G t) +
      (∫ t in (0:ℝ)..T, ‖F t - G t‖) := by
  have sub : uIcc (0:ℝ) r ⊆ uIcc (0:ℝ) T := by
    rw [uIcc_of_le m.1,uIcc_of_le (m.1.trans m.2)]
    exact Icc_subset_Icc le_rfl m.2
  rw [← sub_le_iff_le_add',← intervalIntegral.integral_sub (hf.mono_set sub) (hg.mono_set sub)]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm m.1).trans
    (intervalIntegral.integral_mono_interval le_rfl m.1 m.2
      (Eventually.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm)

variable {Z : Spectrum} {T H : ℝ} {v : ℝ → Wind} (data : PhysicalData Z) (ht : 0 < T)
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include data ht slabs

theorem signed_physical_log (fail : ¬ LogRegular Z T) (rule : LogPackRule)
    (absorb : TriadAbsorbRule) (hh : 1 ≤ H) :
    ∃ r ∈ Icc (0:ℝ) T, Real.log (H/2) ≤ packStart (mass (velocity frequency Z)^2) +
      500 * (∫ t in (0:ℝ)..r, signedPhysical v H t) := by
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  obtain ⟨int,conv⟩ := signed_l1 cuts data ht slabs absorb hh
  have cont : ContinuousOn (fun r => ∫ t in (0:ℝ)..r, signedPhysical v H t) (Icc 0 T) := by
    rw [← uIcc_of_le ht.le]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le ht.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mp int
  obtain ⟨r,m,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) cont
  refine ⟨r,m,?_⟩
  let A := packStart (mass (velocity frequency Z)^2)
  let B := ∫ t in (0:ℝ)..r, signedPhysical v H t
  have lim := ((conv.const_add B).const_mul 500).const_add A
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [signed_stopped_log cuts data ht fail rule (zero_lt_one.trans_le hh)] with n peak
  obtain ⟨s,mem,high⟩ := peak
  have est := prefix_cmp mem ((signed_input_cont (cuts n) H (H/4)).intervalIntegrable_of_Icc
    (μ := volume) ht.le) int
  have max : (∫ t in (0:ℝ)..s, signedPhysical v H t) ≤ B := top mem
  exact high.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (est.trans (add_le_add_left max _)) (by norm_num : (0:ℝ) ≤ 500)) A)

theorem signed_physical_le (absorb : TriadAbsorbRule) (hh : 1 ≤ H) {r : ℝ}
    (mem : r ∈ Icc (0:ℝ) T) :
    (∫ t in (0:ℝ)..r, signedPhysical v H t) ≤ packCost v H 0 T := by
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  have int := (signed_l1 cuts data ht slabs absorb hh).1
  have full := similarity_integrable cuts data ht slabs hh (left_mem_Icc.mpr ht.le)
  have sub : uIcc (0:ℝ) r ⊆ uIcc (0:ℝ) T := by
    rw [uIcc_of_le mem.1,uIcc_of_le ht.le]
    exact Icc_subset_Icc le_rfl mem.2
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl mem.1 mem.2
    (Eventually.of_forall (triad_prefix_nonneg H _ H)) full)
  refine intervalIntegral.integral_mono_on_of_le_Ioo mem.1 (int.mono_set sub) (full.mono_set sub) ?_
  intro t m
  have tm : t ∈ Ioo (0:ℝ) T := ⟨m.1,m.2.trans_le mem.2⟩
  exact le_of_tendsto_of_tendsto (signed_point cuts data slabs H tm)
    (similarity_point cuts data slabs H tm)
    (Eventually.of_forall fun n => signed_input_le (cuts n) data absorb (Ioo_subset_Icc_self tm) H _)

theorem signed_physical_iff (rule : LogPackRule) (absorb : TriadAbsorbRule) :
    LogRegular Z T ↔ ∃ H : ℝ, 1 ≤ H ∧ ∀ r ∈ Icc (0:ℝ) T,
      packStart (mass (velocity frequency Z)^2) + 500 *
        (∫ t in (0:ℝ)..r, signedPhysical v H t) < Real.log (H/2) := by
  constructor
  · intro reg
    obtain ⟨C,cap⟩ := (pack_physical_bound data ht slabs rule absorb).mp reg
    let a := packStart (mass (velocity frequency Z)^2) + 500*C
    let H := max 1 (2 * Real.exp (a+1))
    have hh : 1 ≤ H := le_max_left _ _
    have room : Real.exp (a+1) ≤ H/2 := by
      linarith only [show 2*Real.exp (a+1) ≤ H from le_max_right _ _]
    have big := Real.log_le_log (Real.exp_pos _) room
    rw [Real.log_exp] at big
    refine ⟨H,hh,fun r m => ?_⟩
    unfold a at big
    linarith only [big,cap H hh,signed_physical_le data ht slabs absorb hh m]
  rintro ⟨H,hh,cap⟩
  by_contra fail
  obtain ⟨r,m,high⟩ := signed_physical_log data ht slabs fail rule absorb hh
  exact (cap r m).not_ge high

end PeriodicFlow
