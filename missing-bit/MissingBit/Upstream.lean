import MissingBit.Picard
import MissingBit.Regularity

/-!
# Shared upstream history under a fixed schedule

With production fixed as a function of time, only the fourth rate reads the
demand. Projecting out the metabolite therefore gives the same integral
equation for both histories. Its uniqueness forces the first three paths
to coincide even when the demands differ.
-/

open MeasureTheory Set
open scoped NNReal

namespace MissingBit
noncomputable section

/-- Keep the first three coordinates and set the fourth to zero. -/
private def upstream : State →L[ℝ] State :=
  ContinuousLinearMap.pi fun i => if i = 3 then 0 else ContinuousLinearMap.proj i

private theorem physical_upstream {x : State} (hx : Physical x) : Physical (upstream x) := by
  intro i
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact hx 2
  · change (0 : ℝ) ∈ Icc 0 3
    norm_num

private def upstreamField (p : Plant) (d v : ℝ → ℝ) (t : ℝ) (x : State) : State :=
  upstream (clipped p d (fixed v) t x)

/-- The retained rates ignore both the demand and the discarded coordinate. -/
private theorem projected_rates (p : Plant) (d e v : ℝ → ℝ) (t : ℝ) {x : State}
    (hx : Physical x) :
    upstream (rhs p e (fixed v) t x) = upstreamField p d v t (upstream x) := by
  rw [upstreamField, clipped, clip_eq (physical_upstream hx)]
  funext i
  fin_cases i <;> rfl

variable {d e v : ℝ → ℝ} {x₀ : State} {x y : ℝ → State}

private theorem upstream_integrable (p : Plant) (hd : Demand d) (hv : Policy (fixed v))
    (z : ℝ → State) (hz : ContinuousOn z horizon) :
    IntervalIntegrable (fun t => upstreamField p d v t (z t)) volume 0 25 := by
  have h := clipped_integrable p hd hv z hz
  exact ⟨upstream.integrable_comp h.1, upstream.integrable_comp h.2⟩

/-- Project the integral equation over each prefix of the observation interval. -/
private theorem projected_solution (p : Plant) (hd : Demand d) (hv : Policy (fixed v))
    (hx : IntegralSolution (rhs p e (fixed v)) x₀ x) (px : ∀ t ∈ horizon, Physical (x t)) :
    IntegralSolution (upstreamField p d v) (upstream x₀) (upstream ∘ x) := by
  have hc := upstream.continuous.comp_continuousOn hx.cont
  refine ⟨hc, upstream_integrable p hd hv _ hc, ?_⟩
  intro t ht
  have hsub : uIcc (0 : ℝ) t ⊆ horizon :=
    uIcc_subset_Icc (left_mem_Icc.mpr (by norm_num)) ht
  have hprefix : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 25 := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 25)]
    exact hsub
  rw [Function.comp_apply, hx.eqn t ht, map_add,
    ← upstream.intervalIntegral_comp_comm (hx.integrable.mono_set hprefix)]
  apply congrArg (upstream x₀ + ·)
  apply intervalIntegral.integral_congr
  intro s hs
  exact projected_rates p d e v s (px s (hsub hs))

/-- With one prescribed production schedule, all physical solutions from
the same initial state have identical substrate, biomass and enzyme paths. -/
theorem common_upstream (p : Plant) {d e v : ℝ → ℝ} {x₀ : State} {x y : ℝ → State}
    (hd : Demand d) (hv : Policy (fixed v))
    (hx : IntegralSolution (rhs p d (fixed v)) x₀ x)
    (hy : IntegralSolution (rhs p e (fixed v)) x₀ y)
    (px : ∀ t ∈ horizon, Physical (x t)) (py : ∀ t ∈ horizon, Physical (y t)) :
    ∀ t ∈ horizon, x t 0 = y t 0 ∧ x t 1 = y t 1 ∧ x t 2 = y t 2 := by
  obtain ⟨L, hL⟩ := clipped_lipschitz p hd hv
  have hlip : ∃ K : ℝ≥0, ∀ t ∈ horizon, LipschitzWith K (upstreamField p d v t) :=
    ⟨‖upstream‖₊ * L, fun t ht => upstream.lipschitzWith.comp (hL t ht)⟩
  have heq := integral_unique _ hlip (upstream_integrable p hd hv)
    (projected_solution p hd hv hx px) (projected_solution p hd hv hy py)
  intro t ht
  exact ⟨congrFun (heq ht) 0, congrFun (heq ht) 1, congrFun (heq ht) 2⟩

end
end MissingBit
