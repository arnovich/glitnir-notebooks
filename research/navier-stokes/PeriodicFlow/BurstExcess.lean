import PeriodicFlow.BurstCost
import PeriodicFlow.BurstCross
import PeriodicFlow.BurstOctave
import PeriodicFlow.BurstSurplus

/-! A time-dependent octave bound charges only the excess above a fixed
floor. Each contribution is weighted by the instantaneous palinstrophy. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

def octaveFloor : ℝ := Real.sqrt (1 / 8192000000)

theorem octave_floor_pos : 0 < octaveFloor := by unfold octaveFloor; positivity

theorem octave_floor_sq : 8192000000 * octaveFloor^2 = 1 := by
  unfold octaveFloor
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- A continuous simultaneous upper bound for the tested dyadic octaves.
The floor makes the integrand nonnegative on the entire window. -/
def OctaveCover (N : ℝ) (u : ℝ → Spectrum) (L H s t : ℝ) (B : ℝ → ℝ) : Prop :=
  ContinuousOn B (Icc s t) ∧ (∀ r ∈ Icc s t, octaveFloor ≤ B r) ∧
  ∀ r ∈ Icc s t, ∀ j : ℕ, 2^j*L < H → criticalBand N (2^j*L) (2*(2^j*L)) u r ≤ B r

def octaveExcess (N : ℝ) (u : ℝ → Spectrum) (B : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ r in s..t, (8192000000*B r^2 - 1)*residenceViscosity N u r

section Crossing

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t A L H : ℝ} {B : ℝ → ℝ}

private theorem octave_excess_cont (cut : LogCut (2^n) T Z u f)
    (hs : 0 ≤ s) (ht : t ≤ T) (cover : OctaveCover (2^n) u L H s t B) :
    ContinuousOn (fun r => (8192000000*B r^2 - 1)*residenceViscosity (2^n) u r) (Icc s t) :=
  ((continuousOn_const.mul (cover.1.pow 2)).sub continuousOn_const).mul
    ((twice_visc_cont cut).mono (Icc_subset_Icc hs ht))

theorem octave_excess_mono (cut : LogCut (2^n) T Z u f) (hs : 0 ≤ s) (ht : t ≤ T)
    (cover : OctaveCover (2^n) u L H s t B) {r v : ℝ}
    (start : s ≤ r) (rv : r ≤ v) (finish : v ≤ t) :
    octaveExcess (2^n) u B r v ≤ octaveExcess (2^n) u B s t := by
  have cont := octave_excess_cont cut hs ht cover
  refine intervalIntegral.integral_mono_interval start rv finish ?_
    (cont.intervalIntegrable_of_Icc (start.trans (rv.trans finish)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have bound := pow_le_pow_left₀ octave_floor_pos.le (cover.2.1 x (Ioc_subset_Icc_self hx)) 2
  exact mul_nonneg (by linarith only [bound,octave_floor_sq]) (rise_viscosity_nonneg _ _ _)

/-- The weighted excess strictly exceeds the final enstrophy on a complete doubling. -/
theorem burst_excess (surplus : BurstSurplusRule)
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 < A)
    (low : viscRate (2^n) u s = A/2) (high : viscRate (2^n) u t = A)
    (range : ∀ r ∈ Icc s t, A/2 ≤ viscRate (2^n) u r ∧ viscRate (2^n) u r ≤ A)
    (hl : 0 < L) (small : L^2*mass Z^2 ≤ A/4) (width : A ≤ 32*octaveFloor*H)
    (cover : OctaveCover (2^n) u L H s t B) :
    A < octaveExcess (2^n) u B s t := by
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have d := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have p := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have e := (octave_excess_cont cut hs ht cover).intervalIntegrable_of_Icc (μ := volume) st
  have rate (r : ℝ) (hr : r ∈ Icc s t) :
      2000000*A^2*viscRate (2^n) u r ≤ residenceViscosity (2^n) u r +
        (8192000000*B r^2 - 1)*residenceViscosity (2^n) u r := by
    have floor := cover.2.1 r hr
    have cap (m : ℕ) (edge : 32*B r*(2^m*L) < A) :
        criticalBand (2^n) (2^m*L) (2*(2^m*L)) u r ≤ B r := by
      apply cover.2.2 r hr m
      have lo : 32*octaveFloor*(2^m*L) ≤ 32*B r*(2^m*L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left floor (by norm_num)) (by positivity)
      exact lt_of_mul_lt_mul_left ((lo.trans_lt edge).trans_le width)
        (mul_nonneg (by norm_num) octave_floor_pos.le)
    have point := burst_octave_rate cut data (sub hr) ha (range r hr).1 hl
      (octave_floor_pos.trans_le floor) small cap
    linarith only [point]
  have cost := intervalIntegral.integral_mono_on st (d.const_mul (2000000*A^2)) (p.add e) rate
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add p e,
    ← visc_loss_eq cut hs st ht,← burst_drain_eq cut hs st ht] at cost
  have work := burst_crossing_work cut data hs st ht ha low high range
  have strict := surplus _ _ _ ha (sub_nonneg.mpr (drain_mono cut hs st ht)) work
  exact lt_of_add_lt_add_left (strict.trans_le cost)

end Crossing

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) (cubic : CubicBarrier)
    (surplus : BurstSurplusRule)
include cuts data ht fail cubic surplus

/-- Failure of the unit transfer limit requires a positive fraction of the
full budget in excess on a shrinking terminal window, for every cover. -/
theorem first_budget_excess
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b c K : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < K ∧ ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      0 < P ∧ K/P ≤ firstObstruction Z ∧
        ∀ B : ℝ → ℝ, OctaveCover (2^n) (u n) (a * Real.sqrt P) (b*P)
          (firstObstruction Z - K/P) (firstObstruction Z) B →
        c*P < octaveExcess (2^n) (u n) B (firstObstruction Z - K/P) (firstObstruction Z) := by
  obtain ⟨c,K,hc,hK,often⟩ := first_burst_cross cuts data ht fail cubic bad
  obtain ⟨a,b,ha,hb,edges⟩ := critical_band_edges (half_pos hc) (mass_nonneg Z)
  have base : a^2*mass Z^2 ≤ c/4 := by
    linarith only [edges,show (0:ℝ) ≤ 1/b^2 by positivity]
  have last := (first_obstruction_spec cuts data ht fail).2.1
  have floor := octave_floor_pos
  refine ⟨a,c/(32*octaveFloor),c,K,ha,by positivity,hc,hK,often.mono ?_⟩
  rintro n ⟨pos,fit,r,v,start,rv,finish,low,high,range⟩
  let P := farDrain (2^n) (u n) (firstObstruction Z)
  let L := a*Real.sqrt P
  let H := c/(32*octaveFloor)*P
  have hp : 0 < P := pos
  have hl : 0 < L := by unfold L; positivity
  have small : L^2*mass Z^2 ≤ c*P/4 := by
    unfold L
    rw [mul_pow,Real.sq_sqrt hp.le]
    linarith only [mul_le_mul_of_nonneg_right base hp.le]
  have width : c*P ≤ 32*octaveFloor*H := by
    unfold H
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  refine ⟨pos,fit,?_⟩
  intro B cover
  have incl := Icc_subset_Icc start finish
  have rest : OctaveCover (2^n) (u n) L H r v B :=
    ⟨cover.1.mono incl,fun x h => cover.2.1 x (incl h),fun x h => cover.2.2 x (incl h)⟩
  have cut := (cuts n).shorten last
  have nonneg := sub_nonneg.mpr fit
  have excess := burst_excess surplus cut data (nonneg.trans start) rv.le finish
    (mul_pos hc hp) low high range hl small width rest
  exact excess.trans_le (octave_excess_mono cut nonneg le_rfl cover start rv.le finish)

/-- Vanishing relative weighted excess suffices for the unit transfer limit.
The covering function may depend on the cutoff, window and tolerance. -/
theorem first_transfer_of_excess
    (quiet : ∀ a b K ε : ℝ, 0 < a → 0 < b → 0 < K → 0 < ε → ∀ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      ∃ B : ℝ → ℝ, OctaveCover (2^n) (u n) (a * Real.sqrt P) (b*P)
        (firstObstruction Z - K/P) (firstObstruction Z) B ∧
        octaveExcess (2^n) (u n) B (firstObstruction Z - K/P) (firstObstruction Z) ≤ ε*P) :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) := by
  by_contra bad
  obtain ⟨a,b,c,K,ha,hb,hc,hK,often⟩ := first_budget_excess cuts data ht fail cubic surplus bad
  obtain ⟨n,⟨_,_,all⟩,B,cover,late⟩ := (often.and_eventually (quiet a b K c ha hb hK hc)).exists
  exact (all B cover).not_ge late

end PeriodicFlow
