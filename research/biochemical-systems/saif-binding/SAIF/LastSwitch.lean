import SAIF.Chronology
import SAIF.WaitingExample

/-! # The last permissible switch for a capacity of 0.345 -/

namespace SAIF
open Set Tube Tube.Strip

theorem extended {τ L : ℝ} {n : ℕ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hn : 0 < n) (eq : 14 + (n:ℝ)/10 = τ) (ok : extra n = true) (hx : LoadBounds τ L X) :
    (longer n).holds false (coord (X τ)) := by
  have move : Route false Sharp.entry (longer n) (n/10) (192/100) (193/100) .either := by
    refine route (m := 100) (n := n) (k := 4) (target := trimmed false (longer n))
      (low := milli 1920) (high := milli 1930) (by decide) hn ?_
      (by norm_num [mid_milli]) (by norm_num [mid_milli]) ok
    rw [mid_milli]
    ring
  have H := (move (l := 14) hx.run.left (by norm_num) eq.le (Sharp.at_fourteen hτ hx)).2
  rwa [eq] at H

theorem at_156 : Above (156/10) (345/1000) := by
  rw [show (345/1000:ℝ) = capacityUnit 3450 by norm_num [capacityUnit]]
  have hτ : (156/10:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  exact floor_case hτ (by norm_num [capacityUnit]) above_target
    (fun _ hx => extended hτ (by decide : 0 < 16) (by norm_num) wait₁ hx)

theorem at_158 : Below (158/10) (345/1000) := by
  rw [show (345/1000:ℝ) = capacityUnit 3450 by norm_num [capacityUnit]]
  have hτ : (158/10:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  exact dip_case hτ below_target
    (fun _ hx => extended hτ (by decide : 0 < 18) (by norm_num) wait₂ hx)

theorem last_switch :
    ∃! t, t ∈ Ioo (156/10:ℝ) (158/10) ∧ boundary t = 345/1000 := by
  have a : (156/10:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  have b : (158/10:ℝ) ∈ Icc (14:ℝ) 87 := by norm_num
  have sub : Icc (156/10:ℝ) (158/10) ⊆ Icc (14:ℝ) 87 := Icc_subset_Icc a.1 b.2
  obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo' (by norm_num : (156/10:ℝ) ≤ 158/10)
    (boundary_continuous.mono sub)
    ⟨right_strict b (by norm_num) at_158,left_strict a (by norm_num) at_156⟩
  refine ⟨t,⟨ht,eq⟩,?_⟩
  intro u hu
  exact boundary_decreases.injOn (sub (Ioo_subset_Icc_self hu.1))
    (sub (Ioo_subset_Icc_self ht)) (hu.2.trans eq.symm)

theorem safe_until {τ t L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (ht : t ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L) (hit : boundary t = L)
    (hx : LoadBounds τ L X) :
    (∀ s ∈ Icc τ 100, X s 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ τ ≤ t := by
  rw [safe_iff hτ hL hx, ← hit]
  constructor
  · intro order
    exact le_of_not_gt (fun lt => (boundary_decreases ht hτ lt).not_ge order)
  · exact boundary_decreases.antitoneOn hτ ht

end SAIF
