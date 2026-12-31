module

public import Bridge.Close
public import Bridge.Cost
public import Bridge.FiniteSupply

/-!
# Finite-reserve ceiling from the deposited start

Before the event, prove that LPA and PA together never exceed 737 µM.
After the event, the ceiling follows from the cost of the two chains
per PA without any restriction on how the reserve is drawn down.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

variable {γ T t : ℝ} {pre z : ℝ → X} {d : ℝ → ℝ}

/-- Precursor concentrations measured in molecules of LPA or PA per
unit volume. No information at the event is supplied. -/
theorem Phase.precursor_bound (hz : Phase 0 8000 pre) (h0 : pre 0 = start)
    (ht : t ∈ Icc 0 8000) :
    (∑ i, pre t (lpa i)) + (∑ i, pre t (pa i)) ≤ 737 := by
  have he (a : ℝ) (ha : a ∈ Icc 0 8000) : FiniteCurves.Bounds (pre a) :=
    ⟨hz.feasible h0 ha, (hz.enclosed h0 ha).total, (hz.enclosed h0 ha).s,
      hz.unused_bounds h0 ha, (hz.early_costs h0 ha).2⟩
  have hi := FiniteCurves.unused_stock hz h0 he ht
  change stock (pre t) + (∑ i, pre t (pa i)) + (∑ i, pre t (lpa i)) ≤ stock (pre t) + 737 at hi
  linarith only [hi]

/-- Valid for any nonnegative continuous concentration profile whose
signed cumulative input at time t is at most 5 µM. -/
theorem CostPath.finite_budget (h : CostPath γ d T z)
    (hz : Phase 0 8000 pre) (h0 : pre 0 = start) (he : z 0 = pre 8000)
    (ht : t ∈ Icc 0 T) (hb : externalUsed d z t ≤ 5) :
    produced z t ≤ 764.500005 + malonylMade γ z t / 14 := by
  have ha : (8000 : ℝ) ∈ Icc 0 8000 := by norm_num
  have hc : Z₇ (z 0) ≤ 7 * (50.00001 + (∑ i, pre 8000 (lpa i)) + 2 * ∑ i, pre 8000 (pa i)) := by
    rw [he]
    exact hz.pre_cost_bound h0 ha (by norm_num) (by norm_num)
  have hl : 0 ≤ ∑ i, pre 8000 (lpa i) :=
    Finset.sum_nonneg fun i _ => (hz 8000 ha).1 (lpa i)
  linarith only [h.requirement ht, hc, hl, hb, hz.precursor_bound h0 ha]

/-- In the freely depleting model with ACC_FabD switched off at
the event, this bound holds on every finite post-event horizon. -/
theorem Reserve.finite_ceiling (h : Reserve 0 T d z)
    (hz : Phase 0 8000 pre) (h0 : pre 0 = start) (he : z 0 = pre 8000)
    (hd : d 0 = 5) (ht : t ∈ Icc 0 T) :
    produced z t ≤ 764.500005 := by
  have hb := (h.external_limit ht).trans_eq hd
  simpa [malonylMade] using h.finite_budget hz h0 he ht hb

end Bridge
