module

public import Bridge.Derivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The synthesis counter is an integral of the sixteen PA conversions.
A switch between two autonomous equations retains all 69 concentrations. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

def gross (x : X) := ∑ i, synthesis x i
def produced (z : ℝ → X) (t : ℝ) := ∫ u in (0 : ℝ)..t, gross (z u)
def trace (d : ℝ) (z : ℝ → X) (t : ℝ) := view d (z t) (produced z t)

theorem produced_zero (z : ℝ → X) : produced z 0 = 0 := by simp [produced]

variable {d T : ℝ} {z : ℝ → X}

theorem Phase.gross_continuous (hz : Phase d T z) :
    ContinuousOn (fun s => gross (z s)) (Icc 0 T) := by
  intro t ht
  have hc := (hz t ht).2.continuousWithinAt
  have hg : ContDiffAt ℝ 1 gross (z t) := by
    apply ContDiffAt.sum
    intro i _
    have hp := smooth_coord (pa i) (z t)
    have hn : 0 < 10 + z t (pa i) := add_pos_of_pos_of_nonneg (by norm_num) ((hz t ht).1 _)
    exact contDiffAt_const.mul (hp.fun_div (contDiffAt_const.add hp) hn.ne')
  exact hg.continuousAt.comp_continuousWithinAt hc

theorem Phase.deriv_produced (hz : Phase d T z) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (produced z) (gross (z t)) (Icc 0 T) t := by
  have hc := hz.gross_continuous
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right _
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  apply ContinuousOn.intervalIntegrable
  exact hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)

theorem Phase.balance (hz : Phase d T z) (hd : 0 ≤ d) (he : Totals (z 0)) :
    Balance (trace d z) (Icc 0 T) := by
  have hp := hz.totals hd he
  have der (t : ℝ) (ht : t ∈ Icc 0 T) {n : ℕ} (f : Fin n → Species) :
      HasDerivWithinAt (fun s => ∑ i, z s (f i)) (system d (group f) (z t)) (Icc 0 T) t := by
    simpa only [total_group] using (system_regular hd).deriv_total (hz t ht).2 (group f)
  exact ⟨fun t ht => view_physical (hz t ht).1 hd (hp t ht) _,
    fun t ht => (der t ht b).congr_deriv (drift_b d _ (hp t ht)),
    fun t ht => (der t ht c).congr_deriv (drift_c d _ (hp t ht)),
    fun t ht => (der t ht lpa).congr_deriv (drift_L d _ _),
    fun t ht => (der t ht pa).congr_deriv (drift_P d _ _),
    fun t ht => (der t ht pl).congr_deriv (drift_W d _ _),
    hz.deriv_produced⟩

/-- The state at pre-event time 8000 is exactly the state at post-event
time 0. Only the fixed donor changes. Times are local to each phase. -/
structure Run (pre post : ℝ → X) : Prop where
  initial : pre 0 = start
  before : Phase 0 8000 pre
  event : post 0 = pre 8000
  after : Phase 5 600 post

theorem run_exists : ∃ pre post, Run pre post := by
  obtain ⟨pre, h, hp⟩ := (system_regular (le_refl 0)).solution start_nonneg
    (by norm_num : (0 : ℝ) ≤ 8000)
  obtain ⟨post, he, hq⟩ := (system_regular (by norm_num : (0 : ℝ) ≤ 5)).solution
    (hp 8000 (by norm_num)).1 (by norm_num : (0 : ℝ) ≤ 600)
  exact ⟨pre, post, h, hp, he, hq⟩

theorem Run.unique {p q r s : ℝ → X} (h : Run p q) (k : Run r s) :
    EqOn p r (Icc 0 8000) ∧ EqOn q s (Icc 0 600) := by
  have he := (system_regular (le_refl 0)).unique h.before k.before (h.initial.trans k.initial.symm)
  exact ⟨he, (system_regular (by norm_num : (0 : ℝ) ≤ 5)).unique h.after k.after
    (h.event.trans ((he (by norm_num)).trans k.event.symm))⟩

theorem Run.balances {pre post : ℝ → X} (h : Run pre post) :
    Balance (trace 0 pre) (Icc 0 8000) ∧ Balance (trace 5 post) (Icc 0 600) := by
  have he : Totals (pre 0) := h.initial.symm ▸ start_totals
  have he' : Totals (post 0) := h.event.symm ▸ h.before.totals le_rfl he 8000 (by norm_num)
  exact ⟨h.before.balance le_rfl he, h.after.balance (by norm_num) he'⟩

end Bridge
