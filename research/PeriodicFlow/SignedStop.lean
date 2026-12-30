import PeriodicFlow.SignedBalance
import PeriodicFlow.LogPackLaw

/-! A signed prefix may fall again, so the endpoint of the measurement
is selected on the same trajectory as the enstrophy crossing. -/
namespace PeriodicFlow
open Filter Set

theorem signed_reach {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t H : ℝ}
    (rule : LogPackRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (hh : 0 < H) (hn : H ≤ (2:ℝ)^n) (hit : H/2 ≤ 10000*(1+viscRate (2^n) u t)) :
    ∃ r ∈ Icc s t, Real.log (H/2) ≤ packStart (viscRate (2^n) u s) +
      500 * (∫ x in s..r, signedInput H (H/4) u x) := by
  let D := viscRate (2^n) u
  let y := fun x => 10000*(1+D x)
  have nn (x : ℝ) : 0 ≤ D x := visc_rate_nonneg _ _ _
  have log (x : ℝ) (high : H/2 ≤ y x) : Real.log (H/2) ≤ Real.log 10000 + Real.log (1+D x) := by
    have pos := nn x
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (half_pos hh) high
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have cont : ContinuousOn y (Icc s t) :=
    continuousOn_const.mul (continuousOn_const.add ((visc_rate_cont cut).mono sub))
  rcases le_total (H/2) (y s) with paid|start
  · refine ⟨s,left_mem_Icc.mpr st,?_⟩
    rw [intervalIntegral.integral_same,packStart]
    change Real.log (H/2) ≤ Real.log 10000 + Real.log (1+D s) + 500*D s + 500*0
    linarith only [log s paid,nn s]
  obtain ⟨r,mem,eq,before⟩ := pack_contact cont st start hit
  have hk : 1 ≤ H/4 := by unfold y at start; linarith only [nn s,start]
  have low (x : ℝ) (hx : x ∈ Icc s r) : 5000*(1+D x) ≤ H/4 := by
    have under := before x hx
    unfold y at under
    linarith only [under]
  have charge := signed_balance rule cut data hs mem.1 (mem.2.trans ht) hk
    (by linarith : 4*(H/4) ≤ H) hn low
  refine ⟨r,mem,?_⟩
  have last := log r eq.ge
  unfold D at last
  unfold packStart
  linarith only [last,charge]

variable {Z : Spectrum} {T H : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem signed_stopped_log (fail : ¬ LogRegular Z T) (rule : LogPackRule) (hh : 0 < H) :
    ∀ᶠ n in atTop, ∃ r ∈ Icc (0:ℝ) T,
      Real.log (H/2) ≤ packStart (mass (velocity frequency Z)^2) +
        500 * (∫ x in (0:ℝ)..r, signedInput H (H/4) (u n) x) := by
  obtain ⟨pos,last,_⟩ := first_obstruction_spec cuts data ht fail
  have peak := obstruction_late_peak cuts data ht fail (half_pos pos) (half_lt_self pos) H
  have large := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop H)
  filter_upwards [peak,large] with n high hn
  obtain ⟨t,mem,big⟩ := high
  have finish := mem.2.trans last
  obtain ⟨r,ok,pass⟩ := signed_reach rule (cuts n) data le_rfl ((half_pos pos).trans mem.1).le
    finish hh hn (by linarith only [hh,big])
  exact ⟨r,⟨ok.1,ok.2.trans finish⟩,pass.trans (add_le_add_left
    (pack_start_mono (visc_rate_nonneg _ _ _) (transit_initial (cuts n) data)) _)⟩

end PeriodicFlow
