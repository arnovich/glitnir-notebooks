import Readout.Mismatch
import Readout.Recovery

/-! # An inverse bound even without a switch log

The earlier solution is the only one with occupied sites up to the
second switch. Once both runs are loaded, the scalar comparison takes
over. The theorem uses only the observation history up to the query.
-/

namespace Readout
open Set SAIF Real

private theorem ordered {a b T ε : ℝ} {X Y : ℝ → State}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (hT : T ∈ Icc (0 : ℝ) 100) (he : 0 ≤ ε)
    (close : ∀ t ∈ Icc 0 T, |total X t - total Y t| ≤ ε) (hab : a ≤ b) :
    |X T 1 - Y T 1| ≤ ε + (5/2 * (ε + 22 * (ε * (b-a))) + √(26*ε)) := by
  let R := 5/2 * (ε + 22 * (ε * (b-a))) + √(26*ε)
  have size : ε ≤ R := by
    unfold R
    linarith [Real.sqrt_nonneg (26*ε), mul_nonneg he (sub_nonneg.mpr hab)]
  have l : Icc (0 : ℝ) a ⊆ Icc 0 b := Icc_subset_Icc le_rfl hab
  have common : EqOn X Y (Icc 0 a) :=
    phase_unique hx.run.left (fun t ht => (hy.run.left t (l ht)).mono l)
      (hx.run.start.trans hy.run.start.symm)
      (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (hx.before t ht 3).1)
      (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (hy.before t (l ht) 3).1)
      (field_lip 0)
  change |X T 1 - Y T 1| ≤ ε + R
  rcases le_total T a with early | started
  · rw [common ⟨hT.1, early⟩, sub_self, abs_zero]
    linarith
  have mismatch (s : ℝ) (as' : a ≤ s) (sb : s ≤ b) (st : s ≤ T) :
      |X s 4 - Y s 4| ≤ R := by
    have left : Icc a s ⊆ Icc a (100 : ℝ) := Icc_subset_Icc le_rfl (sb.trans hb.2)
    have right : Icc a s ⊆ Icc (0 : ℝ) b := Icc_subset_Icc ha.1 sb
    have sub : Icc a s ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha.1 st
    have first : a ∈ Icc (0 : ℝ) a := ⟨ha.1, le_rfl⟩
    have hp := hx.before a first 4
    have w : Mismatch a s ε X Y :=
      ⟨fun t ht => (hx.run.right t (left ht)).mono left,
      fun t ht => (hy.run.left t (right ht)).mono right,
      fun t ht => hx.after t (left ht), fun t ht => hy.before t (right ht),
      fun t ht => peak ha hx.run hx.before hx.after hx.material hx.controller t
        ⟨ha.1.trans ht.1, (left ht).2⟩,
      common first, le_antisymm hp.2 hp.1, he, fun t ht => close t (sub ht)⟩
    have stop : s ∈ Icc a s := ⟨as', le_rfl⟩
    have zero : Y s 4 = 0 := le_antisymm (w.py s stop 4).2 (w.py s stop 4).1
    rw [zero, sub_zero, abs_of_nonneg (w.px s stop 4).1]
    unfold R
    linarith only [w.hidden_occupancy as', mul_le_mul_of_nonneg_left (sub_le_sub_right sb a) he]
  rcases le_total T b with middle | late
  · have c := mismatch T started middle le_rfl
    have q := close T ⟨hT.1, le_rfl⟩
    unfold total at q
    obtain ⟨cl, cu⟩ := abs_le.mp c
    obtain ⟨ql, qu⟩ := abs_le.mp q
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have data (t : ℝ) (ht : t ∈ Icc b T) :=
    close t ⟨hb.1.trans ht.1, ht.2⟩
  have result := free_error (loaded_binding hx hab hT.2) (loaded_binding hy le_rfl hT.2)
    (by norm_num) (by norm_num) (he.trans size) (D := 0) le_rfl
    (by simpa using mismatch b hab le_rfl late)
    (fun t ht => (data t ht).trans size) (fun _ _ => by simpa using he.trans size)
    T ⟨late, le_rfl⟩
  rw [zero_mul, add_zero, show total X T - X T 4 = X T 1 by simp [total],
    show total Y T - Y T 4 = Y T 1 by simp [total]] at result
  exact result.trans (add_le_add (close T ⟨hT.1, le_rfl⟩) le_rfl)

/-- For any two switch times, uniformly close total histories imply a
square-root plus linear bound on the ambiguity of the current free level.
With zero observation error this gives exact free-level uniqueness. -/
theorem ambiguity {a b T ε : ℝ} {X Y : ℝ → State}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (hT : T ∈ Icc (0 : ℝ) 100) (he : 0 ≤ ε)
    (close : ∀ t ∈ Icc 0 T, |total X t - total Y t| ≤ ε) :
    |X T 1 - Y T 1| ≤ √(26*ε) + (7/2 + 55 * |b-a|)*ε := by
  rcases le_total a b with ab | ba
  · rw [abs_of_nonneg (sub_nonneg.mpr ab)]
    linarith only [ordered ha hb hx hy hT he close ab]
  · have rev (t : ℝ) (ht : t ∈ Icc 0 T) : |total Y t - total X t| ≤ ε := by
      rw [abs_sub_comm]
      exact close t ht
    rw [abs_sub_comm (X T 1), abs_of_nonpos (sub_nonpos.mpr ba)]
    linarith only [ordered hb ha hy hx hT he rev ba]

end Readout
