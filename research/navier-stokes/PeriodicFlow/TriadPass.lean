import PeriodicFlow.BurstThreshold
import PeriodicFlow.OctaveRegular
import PeriodicFlow.TriadWindow

/-! One fixed grid of output octaves. The input pairs are taken
from the full Galerkin cutoff. -/
namespace PeriodicFlow
open Set MeasureTheory

def TriadTest (Z : Spectrum) (N : ℝ) (u : ℝ → Spectrum) (T W : ℝ) : Prop :=
  ∀ j ∈ octaveGrid (Real.sqrt W) (((4*mass Z^2+1)*W)/(32*octaveFloor)),
    let R := 2^j*Real.sqrt W
    ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T → y-x ≤ 1/R^2 →
      (∫ r in x..y, triadLoad N u R r) < octaveFloor/2

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T W : ℝ}

theorem triad_base {N L R : ℝ} {v : ℝ → Spectrum} {s : ℝ} (hr : 0 < R)
    (low : viscRate N v s ≤ L * (octaveFloor/2)) (large : L ≤ R) :
    criticalBand N R (2*R) v s ≤ octaveFloor/2 :=
  le_of_mul_le_mul_left ((octave_enstrophy N R v s).trans
    (low.trans (mul_le_mul_of_nonneg_right large (half_pos octave_floor_pos).le))) hr

theorem triad_grid_quiet (rule : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hw : 1 ≤ W)
    (low : viscRate (2^n) u 0 ≤ Real.sqrt W * (octaveFloor/2))
    (pass : TriadTest Z (2^n) u T W) (x : ℝ) (hx : x ∈ Icc (0:ℝ) T)
    (j : ℕ) (hj : j ∈ octaveGrid (Real.sqrt W) (((4*mass Z^2+1)*W)/(32*octaveFloor))) :
    criticalBand (2^n) (2^j*Real.sqrt W) (2*(2^j*Real.sqrt W)) u x < octaveFloor := by
  have large : Real.sqrt W ≤ 2^j*Real.sqrt W :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))
  have hr := (Real.sqrt_pos.mpr (zero_lt_one.trans_le hw)).trans_le large
  exact triad_quiet rule cut data le_rfl hx.1 hx.2 hr (triad_base hr low large)
    (fun a b ha ab hb => pass j hj a b ha ab (hb.trans hx.2))

theorem triad_rate_from_band {s : ℝ} (hs : 0 ≤ s) (threshold : BurstThresholdRule)
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (hw : 1 ≤ W)
    (low : viscRate (2^n) u s ≤ Real.sqrt W * (octaveFloor/2))
    (quiet : ∀ t ∈ Icc s T, ∀ j ∈ octaveGrid (Real.sqrt W)
      (((4*mass Z^2+1)*W)/(32*octaveFloor)),
      criticalBand (2^n) (2^j*Real.sqrt W) (2*(2^j*Real.sqrt W)) u t < octaveFloor) (x : ℝ) (hx : x ∈ Icc s T) :
    viscRate (2^n) u x < (4*mass Z^2+1)*W := by
  by_contra! high
  have hW := zero_lt_one.trans_le hw
  have hl := Real.sqrt_pos.mpr hW
  have ha : 0 < (4*mass Z^2+1)*W := by positivity
  have start : viscRate (2^n) u s ≤ (4*mass Z^2+1)*W/2 := by
    have tiny : octaveFloor ≤ 1 := by nlinarith [octave_floor_sq]
    have root : Real.sqrt W ≤ W := by nlinarith [Real.sq_sqrt hW.le]
    linarith only [low,root,mul_le_mul_of_nonneg_left tiny hl.le,
      mul_nonneg (sq_nonneg (mass Z)) hW.le]
  have cont := (visc_rate_cont cut).mono (Icc_subset_Icc hs hx.2)
  obtain ⟨a,y,sa,ay,yt,left,right,range⟩ := burst_cross cont hx.1 ha start high
  have small : (Real.sqrt W)^2*mass Z^2 ≤ (4*mass Z^2+1)*W/4 := by
    rw [Real.sq_sqrt hW.le]
    linarith only [hW]
  refine (lt_irrefl _ (burst_more_than_budget threshold cut data (hs.trans sa) ay.le (yt.trans hx.2)
    ha left right range hl octave_floor_pos small ?_ (P := farDrain (2^n) u y -
      farDrain (2^n) u a) ?_))
  · intro r hr j width
    exact (quiet r
      ⟨sa.trans hr.1,hr.2.trans (yt.trans hx.2)⟩ j ((octave_grid_mem hl j).mpr
        ((lt_div_iff₀' (mul_pos (by norm_num) octave_floor_pos)).mpr width))).le
  · rw [octave_floor_sq]
    simpa using ha.le

theorem triad_rate_bound (rule : TriadAbsorbRule) (threshold : BurstThresholdRule)
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (hw : 1 ≤ W)
    (low : viscRate (2^n) u 0 ≤ Real.sqrt W * (octaveFloor/2))
    (pass : TriadTest Z (2^n) u T W) (x : ℝ) (hx : x ∈ Icc (0:ℝ) T) :
    viscRate (2^n) u x < (4*mass Z^2+1)*W := by
  exact triad_rate_from_band le_rfl threshold cut data hw low
    (triad_grid_quiet rule cut data hw low pass) x hx

theorem triad_score_zero (rule : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (hw : 1 ≤ W)
    (low : viscRate (2^n) u 0 ≤ Real.sqrt W * (octaveFloor/2))
    (pass : TriadTest Z (2^n) u T W) (t : ℝ) (fit : 1/W ≤ t) (ht : t ≤ T) :
    octaveScore Z (2^n) u t W = 0 := by
  let H := ((4*mass Z^2+1)*W)/(32*octaveFloor)
  have field (x : ℝ) (hx : x ∈ Icc (0:ℝ) T) (d : ℝ) (k : RefGrid) :
      octaveField (2^n) u (Real.sqrt W) H d x k = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have off : octaveActive (2^n) u (2^j*Real.sqrt W) x = 0 :=
      max_eq_left (sub_nonpos.mpr (triad_grid_quiet rule cut data hw low pass x hx j hj).le)
    simp [off]
  have zero {s v : ℝ} (hs : 0 ≤ s) (sv : s ≤ v) (hv : v ≤ T) (d : ℝ → ℝ) :
      (∫ x in s..v, octaveExchangeRate (2^n) u (Real.sqrt W) H (d x) x) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    rw [uIcc_of_le sv]
    intro x hx
    simp [octaveExchangeRate,field x (Icc_subset_Icc hs hv hx)]
  have early := sub_nonneg.mpr fit
  have late : t-1/W ≤ t := sub_le_self _ (by positivity)
  unfold octaveScore octaveExchange
  simp only [zero le_rfl early (late.trans ht) (fun x => x-(t-1/W)),
    zero early late ht (fun _ => 0),add_zero,mul_zero,zero_mul,H]

end PeriodicFlow
