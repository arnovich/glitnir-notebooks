import Pair.Auxiliary
import Pair.Sufficient

/-! # Exact logarithmic cost of the auxiliary drive

Fix the readout budget S strictly below saturation. Let ε be the permitted
absolute loss in population relative to the one-drive supremum. The set
defining the cost ranges over *all* finite windows, without a duration
penalty or a bound on the instantaneous amplitude. -/

namespace Chain
open Set Filter
noncomputable section

/-- Admissible pump budgets for population tolerance ε. -/
def feasible (g K S ε : ℝ) : Set ℝ :=
  {P | 0 ≤ P ∧ ∃ z ∈ joint g K P S, limit g K S-z ≤ ε}

/-- Infimal pump fluence. The following theorems check nonemptiness and a
lower bound whenever this infimum is used. -/
def required (g K S ε : ℝ) : ℝ := sInf (feasible g K S ε)

variable {g K S ε : ℝ}

theorem feasible_lower (g K S ε : ℝ) : BddBelow (feasible g K S ε) :=
  ⟨0,fun _ h => h.1⟩

theorem feasible_upper (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) (hε : 0 < ε) :
    S+critical_slope g K S*Real.log (1+12/ε) ∈ feasible g K S ε := by
  have hc := critical_slope_pos hg hs cap
  have hl := Real.log_nonneg (show 1 ≤ 1+12/ε from le_add_of_nonneg_right (by positivity))
  exact ⟨by positivity, sufficient_budget hg hk hs cap.le hε⟩

theorem required_upper (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) (hε : 0 < ε) (he : ε ≤ 1) :
    required g K S ε ≤ S+critical_slope g K S*(Real.log 13-Real.log ε) := by
  apply (csInf_le (feasible_lower g K S ε) (feasible_upper hg hk hs cap hε)).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (critical_slope_pos hg hs cap).le
  rw [← Real.log_div (by norm_num) hε.ne']
  apply Real.log_le_log (by positivity)
  field_simp
  linarith only [he]

/-- Every slope strictly below the displayed one works in a lower bound,
with an intercept depending on that slope. -/
theorem required_lower (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) {β : ℝ} (hb : 0 < β)
    (upper : β < critical_slope g K S) :
    ∃ C : ℝ, ∀ ε > 0, β*(-Real.log ε)+C ≤ required g K S ε := by
  obtain ⟨A,hA,h⟩ := tuned_lower hg hk hs cap hb upper
  refine ⟨β*Real.log A,?_⟩
  intro ε hε
  apply le_csInf ⟨_,feasible_upper hg hk hs cap hε⟩
  rintro P ⟨_,z,hz,gap⟩
  have hh := Real.log_le_log (by positivity) ((h P z hz).trans gap)
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  have he : Real.log A-Real.log ε ≤ P/β := by linarith only [hh]
  linear_combination (le_div_iff₀ hb).mp he

private theorem accurate (T : ℝ) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), 0 < ε ∧ ε ≤ 1 ∧ 0 < -Real.log ε ∧ T < -Real.log ε := by
  have hp : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hl := tendsto_atBot.mp Real.tendsto_log_nhdsGT_zero (-(max T 0 + 1))
  filter_upwards [hp,hl] with ε hε he
  have h : Real.log ε < 0 := by linarith only [he,le_max_right T 0]
  exact ⟨hε,(Real.log_neg_iff hε).mp h |>.le,neg_pos.mpr h,
    by linarith only [he,le_max_left T 0]⟩

/-- The leading coefficient is exact. The proof does not assert an
additive O(1) remainder on the lower side. -/
theorem cost_asymptotic (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) :
    Tendsto (fun ε => required g K S ε / (-Real.log ε))
      (nhdsWithin 0 (Ioi 0)) (nhds (critical_slope g K S)) := by
  have hc := critical_slope_pos hg hs cap
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨β,hb,hβ⟩ := exists_between (max_lt hc hx)
    have hpos := (le_max_left 0 x).trans_lt hb
    have hxβ := (le_max_right 0 x).trans_lt hb
    obtain ⟨C,h⟩ := required_lower hg hk hs cap hpos hβ
    filter_upwards [accurate (-C/(β-x))] with ε he
    apply (lt_div_iff₀ he.2.2.1).mpr
    apply lt_of_lt_of_le _ (h ε he.1)
    linarith only [(div_lt_iff₀ (sub_pos.mpr hxβ)).mp he.2.2.2]
  · intro x hx
    filter_upwards [accurate ((S+critical_slope g K S*Real.log 13)/
      (x-critical_slope g K S))] with ε he
    apply (div_lt_iff₀ he.2.2.1).mpr
    apply lt_of_le_of_lt (required_upper hg hk hs cap he.1 he.2.1)
    linarith only [(div_lt_iff₀ (sub_pos.mpr hx)).mp he.2.2.2]

end
end Chain
