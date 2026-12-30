import PeriodicFlow.BurstEnvelope

/-! The two bounds on instantaneous work apply at the same time.
For the actual octave maximum, a positive contribution requires both
an octave above the floor and palinstrophy below the cubic threshold. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

def jointExcess (N : ℝ) (u : ℝ → Spectrum) (B : ℝ → ℝ) (A s t : ℝ) : ℝ :=
  ∫ x in s..t, max 0 (min ((8192000000*B x^2 - 1)*residenceViscosity N u x)
    (2000000*A^3 - residenceViscosity N u x))

private theorem joint_rate {A B D p : ℝ} (high : D ≤ A) (cost : A^2*D ≤ 4096*B^2*p) :
    2000000*A^2*D ≤ p + max 0 (min ((8192000000*B^2 - 1)*p) (2000000*A^3 - p)) := by
  apply sub_le_iff_le_add'.mp
  refine le_trans (le_min ?_ ?_) (le_max_right _ _)
  · linarith only [cost]
  · linarith only [mul_le_mul_of_nonneg_left high (sq_nonneg A)]

/-- A complete doubling on any subinterval forces joint excess on the
full interval. The integrand is nonnegative even away from the rise. -/
theorem burst_joint (surplus : BurstSurplusRule)
    {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t r v A L H : ℝ} {B : ℝ → ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (hs : 0 ≤ s) (ht : t ≤ T)
    (start : s ≤ r) (rv : r ≤ v) (finish : v ≤ t) (ha : 0 < A)
    (low : viscRate (2^n) u r = A/2) (high : viscRate (2^n) u v = A)
    (range : ∀ x ∈ Icc r v, A/2 ≤ viscRate (2^n) u x ∧ viscRate (2^n) u x ≤ A)
    (hl : 0 < L) (small : L^2*mass Z^2 ≤ A/4) (width : A ≤ 32*octaveFloor*H)
    (cover : OctaveCover (2^n) u L H s t B) :
    A < jointExcess (2^n) u B A s t := by
  let F (x : ℝ) := max 0 (min ((8192000000*B x^2 - 1)*residenceViscosity (2^n) u x)
    (2000000*A^3 - residenceViscosity (2^n) u x))
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have inside := Icc_subset_Icc start finish
  have pc := (twice_visc_cont cut).mono sub
  have cont : ContinuousOn F (Icc s t) :=
    continuousOn_const.sup ((((continuousOn_const.mul (cover.1.pow 2)).sub
      continuousOn_const).mul pc).inf (continuousOn_const.sub pc))
  have e := (cont.mono inside).intervalIntegrable_of_Icc (μ := volume) rv
  have p := (pc.mono inside).intervalIntegrable_of_Icc (μ := volume) rv
  have d := ((visc_rate_cont cut).mono (inside.trans sub)).intervalIntegrable_of_Icc (μ := volume) rv
  have rate (x : ℝ) (hx : x ∈ Icc r v) :
      2000000*A^2*viscRate (2^n) u x ≤ residenceViscosity (2^n) u x + F x := by
    have floor := cover.2.1 x (inside hx)
    apply joint_rate (range x hx).2
    refine burst_octave_rate cut data (sub (inside hx)) ha (range x hx).1 hl
      (octave_floor_pos.trans_le floor) small ?_
    intro m edge
    apply cover.2.2 x (inside hx) m
    have lo : 32*octaveFloor*(2^m*L) ≤ 32*B x*(2^m*L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left floor (by norm_num)) (by positivity)
    exact lt_of_mul_lt_mul_left ((lo.trans_lt edge).trans_le width)
      (mul_nonneg (by norm_num) octave_floor_pos.le)
  have cost := intervalIntegral.integral_mono_on rv (d.const_mul (2000000*A^2)) (p.add e) rate
  have hr := hs.trans start
  have hv := finish.trans ht
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add p e,
    ← visc_loss_eq cut hr rv hv,← burst_drain_eq cut hr rv hv] at cost
  have work := burst_crossing_work cut data hr rv hv ha low high range
  have strict := surplus _ _ _ ha (sub_nonneg.mpr (drain_mono cut hr rv hv)) work
  refine (lt_of_add_lt_add_left (strict.trans_le cost)).trans_le ?_
  exact intervalIntegral.integral_mono_interval start rv finish
    (ae_of_all _ fun _ => le_max_left _ _)
    (cont.intervalIntegrable_of_Icc (start.trans (rv.trans finish)))

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

/-- A nonzero terminal correction requires joint excess strictly above
the crossing height on infinitely many cutoffs. The octave maximum and
palinstrophy both come from the same Galerkin solution. -/
theorem first_joint_excess (cubic : CubicBarrier) (surplus : BurstSurplusRule)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b c K : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < K ∧ ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      let B := octavePeak (2^n) (u n) (a * Real.sqrt P) (b*P)
      0 < P ∧ K/P ≤ firstObstruction Z ∧
      c*P < jointExcess (2^n) (u n) B (c*P) (firstObstruction Z - K/P) (firstObstruction Z) := by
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
  have nonneg := sub_nonneg.mpr fit
  have cover := (octave_peak_spec (H := H) (cuts n) hl nonneg last).1
  exact ⟨pos,fit,burst_joint surplus (cuts n) data nonneg last start rv.le finish
    (mul_pos hc hp) low high range hl small width cover⟩

/-- It suffices to bound the joint excess by the crossing height.
Equality is allowed and the ratio need not tend to zero. -/
theorem first_transfer_of_joint_excess (cubic : CubicBarrier) (surplus : BurstSurplusRule)
    (quiet : ∀ a b c K : ℝ, 0 < a → 0 < b → 0 < c → 0 < K → ∀ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      let B := octavePeak (2^n) (u n) (a * Real.sqrt P) (b*P)
      jointExcess (2^n) (u n) B (c*P) (firstObstruction Z - K/P) (firstObstruction Z) ≤ c*P) :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) := by
  by_contra bad
  obtain ⟨a,b,c,K,ha,hb,hc,hK,often⟩ :=
    first_joint_excess cuts data ht fail cubic surplus bad
  obtain ⟨n,⟨_,_,excess⟩,small⟩ := (often.and_eventually (quiet a b c K ha hb hc hK)).exists
  exact excess.not_ge small

end PeriodicFlow
