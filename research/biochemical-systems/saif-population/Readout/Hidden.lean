import Readout.Crossing
import Readout.ShortWindow

/-! # A common noisy history compatible with opposite tracking decisions -/

namespace Readout
open Set SAIF

private theorem prefix_eq {a : ℝ} {X Y : ℝ → State} (ha : a ∈ Icc (0 : ℝ) 100)
    (hx : ResourceBounds a X) (hy : ResourceBounds 100 Y) :
    EqOn X Y (Icc 0 a) := by
  have sub : Icc (0 : ℝ) a ⊆ Icc 0 100 := Icc_subset_Icc le_rfl ha.2
  exact phase_unique hx.run.left (fun t ht => (hy.run.left t (sub ht)).mono sub)
    (hx.run.start.trans hy.run.start.symm)
    (fun t ht => kappa_pos.trans_le (hx.denominator t (sub ht)))
    (fun t ht => kappa_pos.trans_le (hy.denominator t (sub ht))) (field_lip 0)

/-- For any small lag h, there are two physical runs switching h apart.
At the second switch, free output is on opposite sides of the lower
tracking threshold, with margin at least 0.7h on each side.
The same record fits both totals from startup, to within 1.6h². -/
theorem hidden_step (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) (1/20)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 65 ∧
    ∃ U V : ℝ → State, ResourceBounds τ U ∧ ResourceBounds (τ+h) V ∧
      U (τ+h) 1 ≤ 9/5 - 7/10*h ∧ V (τ+h) 1 ∈ Icc (9/5 + 7/10*h) (11/5) ∧
      ∃ m : ℝ → ℝ, ∀ t ∈ Icc 0 (τ+h),
        |total U t - m t| ≤ 8/5*h^2 ∧ |total V t - m t| ≤ 8/5*h^2 := by
  obtain ⟨R, ref⟩ := resources_at 100 (by norm_num)
  obtain ⟨τ, pos, hi, hit, rise⟩ := crossing ref
    (show 9/5 + 4/5*h ∈ Ioc (0 : ℝ) (46/25) from
      ⟨by linarith [hh.1], by linarith [hh.2]⟩)
  have a : τ ∈ Icc (0 : ℝ) 100 := ⟨pos.le, by linarith⟩
  have b : τ+h ∈ Icc (0 : ℝ) 100 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have ab : τ ≤ τ+h := le_add_of_nonneg_right hh.1.le
  obtain ⟨U, hu⟩ := resources_at τ a
  obtain ⟨V, hv⟩ := resources_at (τ+h) b
  have same : EqOn U V (Icc 0 τ) :=
    (prefix_eq a hu ref).trans ((prefix_eq b hv ref).symm.mono (Icc_subset_Icc le_rfl ab))
  have start : τ ∈ Icc (0 : ℝ) τ := ⟨pos.le, le_rfl⟩
  have eqU := prefix_eq a hu ref start
  have eqV := prefix_eq b hv ref (show τ ∈ Icc (0 : ℝ) (τ+h) from ⟨pos.le, ab⟩)
  have empty : R τ 4 = 0 := le_antisymm (ref.before τ a 4).2 (ref.before τ a 4).1
  have sl : Icc τ (τ+h) ⊆ Icc τ 100 := Icc_subset_Icc le_rfl b.2
  have sr : Icc τ (τ+h) ⊆ Icc 0 (τ+h) := Icc_subset_Icc pos.le le_rfl
  have st : Icc τ (τ+h) ⊆ Icc 0 100 := Icc_subset_Icc pos.le b.2
  have w : Window U 2 τ h :=
    ⟨hh, fun t ht => (hu.run.right t (sl ht)).mono sl, fun t ht => hu.after t (sl ht),
    fun t ht => peak a hu.run hu.before hu.after hu.material hu.controller t (st ht),
    by rw [eqU, hit], by rw [eqU, hit]; exact rise, by rw [eqU, empty]⟩
  have v : Window V 0 τ h :=
    ⟨hh, fun t ht => (hv.run.left t (sr ht)).mono sr, fun t ht => hv.before t (sr ht),
    fun t ht => peak b hv.run hv.before hv.after hv.material hv.controller t (st ht),
    by rw [eqV, hit], by rw [eqV, hit]; exact rise, by rw [eqV, empty]⟩
  refine ⟨τ, pos, hi, U, V, hu, hv, w.falls, v.stays,
    fun t => (total U t + total V t)/2, ?_⟩
  intro t ht
  have bound : |total U t - total V t| ≤ 16/5*h^2 := by
    rcases le_total t τ with before | after
    · simp only [total, same ⟨ht.1, before⟩, sub_self, abs_zero]
      positivity
    · exact w.close v (same start) t ⟨after, ht.2⟩
  obtain ⟨lb, ub⟩ := abs_le.mp bound
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end Readout
