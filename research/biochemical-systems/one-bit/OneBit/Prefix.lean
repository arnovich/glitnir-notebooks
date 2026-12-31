import MissingBit

/-!
# Uniqueness up to a change in the inputs

To compare histories up to time T, set the field to zero afterwards and
hold both paths at their values at T. The stopped paths solve one integral
equation on the original horizon. The integrals ignore the endpoint T,
so the two inputs may already differ at the instant of the reading.
-/

namespace OneBit
open MissingBit Set MeasureTheory
open scoped NNReal
noncomputable section

private def stopped (F : ℝ → State → State) (T t : ℝ) (z : State) : State :=
  if t ≤ T then F t z else 0

variable {F G : ℝ → State → State} {T : ℝ} {x₀ : State} {x : ℝ → State}

/-- Stopping preserves integrability along continuous paths. -/
private theorem stopped_integrable
    (hint : ∀ z : ℝ → State, ContinuousOn z horizon →
      IntervalIntegrable (fun s => F s (z s)) volume 0 25)
    (z : ℝ → State) (hz : ContinuousOn z horizon) :
    IntervalIntegrable (fun s => stopped F T s (z s)) volume 0 25 := by
  have h := hint z hz
  change IntervalIntegrable ((Iic T).indicator (fun s => F s (z s))) volume 0 25
  exact ⟨h.1.indicator measurableSet_Iic, h.2.indicator measurableSet_Iic⟩

/-- Only the rates strictly before T are needed to identify the stopped path. -/
private theorem stopped_solution (ht : T ∈ horizon)
    (hint : ∀ z : ℝ → State, ContinuousOn z horizon →
      IntervalIntegrable (fun s => F s (z s)) volume 0 25)
    (hx : IntegralSolution G x₀ x)
    (same : ∀ s ∈ Ico (0 : ℝ) T, G s (x s) = F s (x s)) :
    IntegralSolution (stopped F T) x₀ (fun t => x (min t T)) := by
  have mem : MapsTo (fun t => min t T) horizon horizon :=
    fun t h => ⟨le_min h.1 ht.1, (min_le_left t T).trans h.2⟩
  have hc : ContinuousOn (fun t => x (min t T)) horizon :=
    hx.cont.comp (by fun_prop : ContinuousOn (fun t => min t T) horizon) mem
  refine ⟨hc, stopped_integrable hint _ hc, ?_⟩
  intro t h
  have hm : min t T ∈ horizon := mem h
  rw [hx.eqn _ hm]
  apply congrArg (x₀ + ·)
  change _ = ∫ s in (0 : ℝ)..t, (Iic T).indicator (fun r => F r (x (min r T))) s
  rw [intervalIntegral.integral_of_le h.1, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, ← intervalIntegral.integral_of_le hm.1]
  apply intervalIntegral.integral_congr_Ioo_of_le hm.1
  intro s hs
  have hsT : s < T := hs.2.trans_le (min_le_right t T)
  simpa only [min_eq_left hsT.le] using same s ⟨hs.1.le, hsT⟩

/-- Both demand and schedule may change at T without changing the state at T. -/
theorem prefix_eq_of_inputs {p : Plant} {x₀ : State} {d e v w : ℝ → ℝ}
    {x y : ℝ → State} {T : ℝ} (hi : Initial x₀)
    (hd : Demand d) (he : Demand e) (hv : Schedule v) (hw : Schedule w)
    (hx : Run p d (fixed v) x₀ x) (hy : Run p e (fixed w) x₀ y) (ht : T ∈ horizon)
    (sameDemand : ∀ s ∈ Ico (0 : ℝ) T, d s = e s)
    (sameSchedule : ∀ s ∈ Ico (0 : ℝ) T, v s = w s) : EqOn x y (Icc 0 T) := by
  have hint := clipped_integrable p hd hv.policy
  obtain ⟨L, hL⟩ := clipped_lipschitz p hd hv.policy
  have lip (t : ℝ) (h : t ∈ horizon) :
      LipschitzWith L (stopped (clipped p d (fixed v)) T t) := by
    unfold stopped
    by_cases hT : t ≤ T
    · simp only [ite_eq_left hT]
      exact hL t h
    · simp only [ite_eq_right hT]
      exact (LipschitzWith.const (0 : State)).weaken zero_le
  have sub : Icc (0 : ℝ) T ⊆ horizon := Icc_subset_Icc le_rfl ht.2
  have sx := stopped_solution ht hint hx.toIntegralSolution (by
    intro s hs
    rw [clipped, clip_eq (hx.bounds hd hv.policy hi s (sub (Ico_subset_Icc_self hs)))])
  have sy := stopped_solution ht hint hy.toIntegralSolution (by
    intro s hs
    rw [clipped, clip_eq (hy.bounds he hw.policy hi s (sub (Ico_subset_Icc_self hs)))]
    simp only [rhs, fixed, sameDemand s hs, sameSchedule s hs])
  have equal := integral_unique _ ⟨L, lip⟩ (stopped_integrable hint) sx sy
  intro t h
  simpa only [min_eq_left h.2] using equal (sub h)

/-- For a common demand, the schedule strictly before T determines the reading at T. -/
theorem prefix_eq {p : Plant} {x₀ : State} {d v w : ℝ → ℝ} {x y : ℝ → State} {T : ℝ}
    (hi : Initial x₀) (hd : Demand d) (hv : Schedule v) (hw : Schedule w)
    (hx : Run p d (fixed v) x₀ x) (hy : Run p d (fixed w) x₀ y) (ht : T ∈ horizon)
    (same : ∀ s ∈ Ico (0 : ℝ) T, v s = w s) : EqOn x y (Icc 0 T) :=
  prefix_eq_of_inputs hi hd hd hv hw hx hy ht (fun _ _ => rfl) same

end
end OneBit
