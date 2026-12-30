import PeriodicFlow.BurstCross
import PeriodicFlow.BurstExcess
import PeriodicFlow.TriadLoad

/-! Any first crossing of B from below B/2 requires geometric input
on a subinterval no longer than one viscous time of the octave. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t R B : ℝ}

theorem triad_growth (rule : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hr : 0 < R)
    (range : ∀ r ∈ Icc s t, B/2 ≤ criticalBand (2^n) R (2*R) u r) :
    criticalBand (2^n) R (2*R) u t - criticalBand (2^n) R (2*R) u s +
      (t-s)*(R^2*(B/2)) ≤ ∫ r in s..t, triadLoad (2^n) u R r := by
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have h := (critical_band_cont cut R (2*R)).mono sub
  have i := ((octave_flow_cont cut R).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have j := ((octave_diss_cont cut R).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have k := ((triad_load_cont cut R).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have d := (i.sub j).const_mul 2
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st h
    (fun r mem => octave_deriv cut ⟨hs.trans_lt mem.1,mem.2.trans_le ht⟩ R) d
  have z : IntervalIntegrable (fun _ => R^2*(B/2)) volume s t := intervalIntegrable_const
  have step := intervalIntegral.integral_mono_on st (d.add z) k (fun r mem => by
    have low := (mul_le_mul_of_nonneg_left (range r mem) (sq_nonneg R)).trans
      (octave_diss_lower _ _ _ hr)
    linarith only [low,triad_load_flow rule cut data (sub mem) hr])
  rwa [intervalIntegral.integral_add d z,eq,intervalIntegral.integral_const,smul_eq_mul] at step

theorem triad_window (rule : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (hr : 0 < R) (hb : 0 < B) (low : criticalBand (2^n) R (2*R) u s ≤ B/2)
    (high : B ≤ criticalBand (2^n) R (2*R) u t) :
    ∃ x y : ℝ, s ≤ x ∧ x < y ∧ y ≤ t ∧ y-x ≤ 1/R^2 ∧
      B/2 ≤ ∫ r in x..y, triadLoad (2^n) u R r := by
  have cont := (critical_band_cont cut R (2*R)).mono (Icc_subset_Icc hs ht)
  obtain ⟨a,y,sa,ay,yt,left,right,range⟩ := burst_cross cont st hb low high
  rcases le_total (y-a) (1/R^2) with short|long
  · have step := triad_growth rule cut data (hs.trans sa) ay.le (yt.trans ht) hr
      (fun r mem => (range r mem).1)
    refine ⟨a,y,sa,ay,yt,short,?_⟩
    rw [left,right] at step
    linarith only [step,mul_nonneg (sub_nonneg.mpr ay.le) (mul_nonneg (sq_nonneg R) (half_pos hb).le)]
  let x := y-1/R^2
  have ax : a ≤ x := by unfold x; linarith only [long]
  have xy : x < y := sub_lt_self _ (by positivity)
  have length : y-x = 1/R^2 := sub_sub_cancel _ _
  have sub : Icc x y ⊆ Icc a y := Icc_subset_Icc ax le_rfl
  have step := triad_growth rule cut data (hs.trans (sa.trans ax)) xy.le (yt.trans ht) hr
    (fun r mem => (range r (sub mem)).1)
  rw [right,length,← mul_assoc,one_div_mul_cancel (by positivity),one_mul] at step
  exact ⟨x,y,sa.trans ax,xy,yt,length.le,
    (le_add_of_nonneg_left (sub_nonneg.mpr (range x ⟨ax,xy.le⟩).2)).trans step⟩

theorem triad_quiet (rule : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hr : 0 < R)
    (base : criticalBand (2^n) R (2*R) u s ≤ octaveFloor/2)
    (cap : ∀ x y : ℝ, s ≤ x → x < y → y ≤ t → y-x ≤ 1/R^2 →
      (∫ r in x..y, triadLoad (2^n) u R r) < octaveFloor/2) :
    criticalBand (2^n) R (2*R) u t < octaveFloor := by
  by_contra! high
  obtain ⟨x,y,sx,xy,yt,len,cost⟩ :=
    triad_window rule cut data hs st ht hr octave_floor_pos base high
  exact (cap x y sx xy yt len).not_ge cost

end PeriodicFlow
