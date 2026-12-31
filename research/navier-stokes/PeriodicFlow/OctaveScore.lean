import PeriodicFlow.OctaveBudget
import PeriodicFlow.OctaveInitial
import PeriodicFlow.OctaveScales

/-! A single scalar test at scale W. It measures signed pair exchanges
on a window of length 1/W with an exponentially discounted prehistory. -/
noncomputable section
namespace PeriodicFlow
open Filter Set

def octaveScore (Z : Spectrum) (N : ℝ) (u : ℝ → Spectrum) (t W : ℝ) :=
  let A := (4*mass Z^2+1)*W
  16384000000*octaveExchange N u (Real.sqrt W) (A/(32*octaveFloor)) 0 (t-1/W) t *
    (2000000*A^2-W)

theorem octave_score_budget (rule : OctaveJointRule) (tangent : OctaveTangentRule)
    {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t W : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hw : 0 < W) (fit : 1/W ≤ t) (ht : t ≤ T)
    (start : ∀ R : ℝ, Real.sqrt W ≤ R → criticalBand (2^n) R (2*R) u 0 ≤ octaveFloor)
    (score : octaveScore Z (2^n) u t W ≤ 1) :
    let A := (4*mass Z^2+1)*W
    jointExcess (2^n) u (octavePeak (2^n) u (Real.sqrt W) (A/(32*octaveFloor)))
      A (t-1/W) t ≤ A := by
  let A := (4*mass Z^2+1)*W
  have cap := (mul_le_mul_of_nonneg_right score (show 0 ≤ 1/W by positivity))
  refine octave_signed_budget rule tangent cut data le_rfl (sub_nonneg.mpr fit)
    (sub_le_self _ (by positivity)) ht (Real.sqrt_pos.mpr hw) (by positivity) start ?_
  rw [sub_sub_cancel]
  unfold octaveScore at cap
  simp only [one_mul] at cap
  rw [mul_assoc,sub_mul,mul_one_div_cancel hw.ne'] at cap
  exact cap

/-- A single lower scale works for every cutoff and all larger W. -/
theorem octave_start_scale {Z : Spectrum} {T : ℝ} (data : PhysicalData Z) (ht : 0 < T) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W → 1/W ≤ T ∧
      ∀ {n : ℕ} {u f : ℝ → Spectrum}, LogCut (2^n) T Z u f →
        ∀ R : ℝ, Real.sqrt W ≤ R → criticalBand (2^n) R (2*R) u 0 ≤ octaveFloor := by
  obtain ⟨L,hl,initial⟩ := octave_initial data
  refine ⟨max (1/T) (L^2),lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro W big
  obtain ⟨fit,edge⟩ := max_le_iff.mp big
  have pos := (sq_pos_of_pos hl).trans_le edge
  refine ⟨(div_le_iff₀' pos).mpr ((div_le_iff₀ ht).mp fit),?_⟩
  intro n u f cut R left
  exact initial cut ht.le R ((Real.le_sqrt_of_sq_le edge).trans left)

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

theorem first_score_cost (surplus : BurstSurplusRule) (rule : OctaveJointRule)
    (tangent : OctaveTangentRule)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ ε W₀ : ℝ, 0 < ε ∧ 0 < W₀ ∧ ∃ᶠ n in atTop,
      let τ := firstObstruction Z
      let P := farDrain (2^n) (u n) τ
      W₀ ≤ ε*P ∧ ∀ W ∈ Icc W₀ (ε*P), 1 < octaveScore Z (2^n) (u n) τ W := by
  let d := 4*mass Z^2+1
  obtain ⟨ε,pos,often⟩ := first_scale_joint cuts data ht fail surplus bad
  obtain ⟨time,last,_⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨W₀,hw,init⟩ := octave_start_scale data time
  have hd : 0 < d := by unfold d; positivity
  have hq := div_pos pos hd
  have room := first_drain_large cuts data ht fail (W₀/(ε/d))
  refine ⟨ε/d,W₀,hq,hw,(often.and_eventually room).mono ?_⟩
  rintro n ⟨⟨_,all⟩,large⟩
  refine ⟨(div_le_iff₀' hq).mp large,?_⟩
  intro W mem
  have posW := hw.trans_le mem.1
  obtain ⟨fit,initial⟩ := init W mem.1
  have level := mem.2
  rw [div_mul_eq_mul_div,le_div_iff₀' hd] at level
  apply lt_of_not_ge
  intro small
  exact (all W posW fit level).not_ge (octave_score_budget rule tangent (cuts n) data
    posW fit last (initial ((cuts n).shorten last)) small)

theorem first_transfer_of_score (surplus : BurstSurplusRule) (rule : OctaveJointRule)
    (tangent : OctaveTangentRule)
    (quiet : ∀ ε W₀ : ℝ, 0 < ε → 0 < W₀ → ∀ᶠ n in atTop,
    let τ := firstObstruction Z
    let P := farDrain (2^n) (u n) τ
    ∃ W ∈ Icc W₀ (ε*P), octaveScore Z (2^n) (u n) τ W ≤ 1) :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) := by
  by_contra bad
  obtain ⟨ε,W₀,he,hW,often⟩ := first_score_cost cuts data ht fail surplus rule tangent bad
  obtain ⟨n,⟨_,all⟩,W,mem,small⟩ := (often.and_eventually (quiet ε W₀ he hW)).exists
  exact (all W mem).not_ge small

end PeriodicFlow
