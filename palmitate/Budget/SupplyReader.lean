module

public import Bridge.FiniteContrast
public import Bridge.PeakClose

/-!
# How large would a finite reserve need to be?

Compare cumulative PA-to-PL conversion in two continuations from the
same pre-event solution. G is the ten-minute fixed-donor reference,
F the alternative, P the common PA concentration at the switch.
Z is a supply allowance in µM of chain equivalents.

The key is to retain P in both cost bounds until the final elimination.
Taking separate worst cases discards information about the shared state.
-/

@[expose] public section
noncomputable section
namespace SupplyReader

open Bridge Turnover Species Set

/-- Four production bounds and the pre-event PA bound. -/
structure Constraints (P F G Z : ℝ) : Prop where
  held : min P 710 + 457 ≤ G
  floor : 796.69 ≤ G
  stock : P ≤ 737
  second : F ≤ P + 50.00001 + Z
  both : 2*F ≤ 787.00001 + P + Z

variable {P F G Z : ℝ}

/-- Weakening a supply allowance leaves the inequalities valid. -/
theorem Constraints.enlarge {Z' : ℝ} (c : Constraints P F G Z) (hz : Z ≤ Z') :
    Constraints P F G Z' :=
  ⟨c.held, c.floor, c.stock, by linarith only [c.second, hz], by linarith only [c.both, hz]⟩

/-- An upper bound on the share supported by a 5 µM reserve. -/
theorem ratio (c : Constraints P F G 5) : F / G ≤ 764.500005 / 1167 := by
  apply (div_le_div_iff₀ (by linarith only [c.floor]) (by norm_num : (0 : ℝ) < 1167)).mpr
  have hh := c.held
  rcases le_total P 710 with hp | hp
  · rw [min_eq_left hp] at hh
    linarith only [c.second, c.both, hh]
  rw [min_eq_right hp] at hh
  linarith only [c.both, c.stock, hh]

variable {pre z y : ℝ → X} {d : ℝ → ℝ} {κ γ T : ℝ}

/-- Reuse the initial PA credit in the fixed-donor output bound. -/
theorem held_credit (h : Change κ pre z) :
    min (warm (pre 8000)).P 710 + 457 ≤ produced z 600 := by
  have ha : (8000 : ℝ) ∈ Icc 0 8000 := by norm_num
  have init : (trace 5 z 0).W + (trace 5 z 0).P ≤ 2740 := by
    change stock (z 0) + (warm (z 0)).P ≤ 2740
    rw [h.event]
    have hi := h.before.inventory_bound h.initial ha
    unfold inventory at hi
    linarith only [hi, State.L_nonneg _ (h.before.feasible h.initial ha).physical]
  have hc : min (warm (z 0)).P 710 + 457 ≤ produced z 600 - produced z 0 :=
    hold_credit h.balance (fun _ _ => rfl) init
  rw [h.event, produced_zero, sub_zero] at hc
  exact hc

/-- Bound the initial cost while retaining the PA term. -/
theorem initial_cost (h : Change κ pre z) :
    (warm (pre 8000)).P ≤ 737 ∧
    Z₇ (pre 8000) ≤ 7 * (787.00001 + (warm (pre 8000)).P) := by
  have ha : (8000 : ℝ) ∈ Icc 0 8000 := by norm_num
  have hi : (warm (pre 8000)).L + (warm (pre 8000)).P ≤ 737 :=
    h.before.precursor_bound h.initial ha
  have hl : 0 ≤ (warm (pre 8000)).L :=
    Finset.sum_nonneg fun i _ => (h.before 8000 ha).1 (lpa i)
  have hc : Z₇ (pre 8000) ≤ 7 * (50.00001 + (warm (pre 8000)).L +
      2 * (warm (pre 8000)).P) := h.before.pre_cost_bound h.initial ha (by norm_num) (by norm_num)
  constructor <;> linarith only [hi, hl, hc]

/-- The alternative can have any nonnegative continuous donor history
and any constant nonnegative ACC_FabD multiplier. Count actual integrated
net donor use plus newly made malonyl-ACP divided by seven. -/
theorem resources (h : Change κ pre z) (k : CostPath γ d T y)
    (he : y 0 = pre 8000) (ht : 0 ≤ T) :
    Constraints (warm (pre 8000)).P (produced y T) (produced z 600)
      (externalUsed d y T + malonylMade γ y T / 7) := by
  obtain ⟨hs, hc⟩ := initial_cost h
  refine ⟨held_credit h, h.production.1, hs, ?_, ?_⟩
  · have h2 := k.second_donor h.before h.initial he (left_mem_Icc.mpr ht)
    rw [produced_zero, he] at h2
    change 7 * (produced y T - 0) ≤ malonylMade γ y T + 7 * externalUsed d y T +
      7 * (50.00001 + (warm (pre 8000)).P) at h2
    linarith only [h2]
  · have hb := k.requirement (right_mem_Icc.mpr ht)
    rw [he] at hb
    linarith only [hb, hc]

/-- With ACC_FabD stopped, the reserve itself is an upper allowance. -/
theorem stopped_budget (h : Change κ pre z) (k : Reserve 0 T d y) (he : y 0 = pre 8000)
    (ht : 0 ≤ T) : Constraints (warm (pre 8000)).P (produced y T) (produced z 600) (d 0) := by
  apply (resources h k.toCostPath he ht).enlarge
  simpa [malonylMade] using k.external_limit (right_mem_Icc.mpr ht)

/-- Every 5 µM reserve with ACC_FabD stopped remains below 65.51%
of the matched ten-minute fixed-donor reference, for any finite horizon. -/
theorem share (h : Change κ pre z) (k : Reserve 0 T d y) (hd : d 0 = 5)
    (he : y 0 = pre 8000) (ht : 0 ≤ T) :
    produced y T / produced z 600 ≤ 764.500005 / 1167 ∧
    produced y T / produced z 600 < 0.6551 := by
  have c := stopped_budget h k he ht
  rw [hd] at c
  exact ⟨ratio c, lt_of_le_of_lt (ratio c) (by norm_num)⟩

end SupplyReader
