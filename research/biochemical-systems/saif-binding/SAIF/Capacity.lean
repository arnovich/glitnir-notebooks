import SAIF.Switch

/-! # A single change from zero to any nonnegative capacity

All five concentrations are continuous across the switch. In particular
the extra sites begin unoccupied. The phase before the switch and its
terminal state are independent of the new capacity.
-/

namespace SAIF
open Set

/-- Each phase includes the common endpoint with its own one-sided derivative. -/
structure LoadRun (τ L : ℝ) (X : ℝ → State) : Prop where
  start : X 0 = 0
  left : solves 0 0 τ X
  right : solves L τ 100 X

/-- Uniqueness compares the physical solution with every solution on the
positive-denominator domain, even if the competitor lacks physical bounds. -/
structure LoadBounds (τ L : ℝ) (X : ℝ → State) : Prop where
  run : LoadRun τ L X
  before : ∀ t ∈ Icc 0 τ, physical 0 (X t)
  after : ∀ t ∈ Icc τ 100, physical L (X t)
  unique : ∀ Y : ℝ → State, LoadRun τ L Y →
    (∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + Y t 3) → EqOn X Y (Icc 0 100)

private theorem load_box {p : State} {L : ℝ} (hL : 0 ≤ L) (hp : physical 0 p) :
    physical L p := by
  intro i
  refine ⟨(hp i).1, (hp i).2.trans ?_⟩
  fin_cases i <;> norm_num [upper] <;> linarith

private theorem load_congr {L a b : ℝ} {X Y : ℝ → State} (h : solves L a b X)
    (same : EqOn Y X (Icc a b)) : solves L a b Y := by
  intro t ht
  rw [same ht]
  exact (h t ht).congr same (same ht)

private theorem positive_denominator {τ L : ℝ} {X : ℝ → State}
    (a : ∀ t ∈ Icc 0 τ, physical 0 (X t)) (b : ∀ t ∈ Icc τ 100, physical L (X t)) :
    ∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + X t 3 :=
  across (τ := τ) (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (a t ht 3).1)
    (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (b t ht 3).1)

/-- The initial zero-capacity equation determines the complete prefix. -/
private theorem common_prefix {τ L M : ℝ} {X Y : ℝ → State} (hτ : τ ≤ 100)
    (hx : LoadRun τ L X) (hy : LoadRun τ M Y)
    (px : ∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + X t 3)
    (py : ∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + Y t 3) : EqOn X Y (Icc 0 τ) :=
  phase_unique hx.left hy.left (hx.start.trans hy.start.symm)
    (fun t ht => px t ⟨ht.1, ht.2.trans hτ⟩) (fun t ht => py t ⟨ht.1, ht.2.trans hτ⟩)
    (field_lip 0)

/-- Existence and uniqueness throughout the horizon for an arbitrary real load. -/
theorem load_exists (τ L : ℝ) (hτ : τ ∈ Icc (14 : ℝ) 87) (hL : 0 ≤ L) :
    ∃ X, LoadBounds τ L X := by
  have lo : 0 ≤ τ := by linarith [hτ.1]
  have hi : τ ≤ 100 := by linarith [hτ.2]
  have ini : physical 0 0 := fun i => ⟨le_rfl, upper_nonneg le_rfl i⟩
  obtain ⟨A, zero, sa, pa⟩ := physical_flow le_rfl lo ini
  obtain ⟨B, join, sb, pb⟩ := physical_flow hL hi (load_box hL (pa τ ⟨lo, le_rfl⟩))
  let X : ℝ → State := fun t => if t ≤ τ then A t else B t
  have xa : EqOn X A (Icc 0 τ) := fun _ ht => ite_eq_left ht.2
  have xb : EqOn X B (Icc τ 100) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hl
    · subst t
      exact (ite_eq_left le_rfl).trans join.symm
    · exact ite_eq_right hl.not_ge
  have run : LoadRun τ L X :=
    ⟨(xa (left_mem_Icc.mpr lo)).trans zero, load_congr sa xa, load_congr sb xb⟩
  have before : ∀ t ∈ Icc 0 τ, physical 0 (X t) := fun t ht => by rw [xa ht]; exact pa t ht
  have after : ∀ t ∈ Icc τ 100, physical L (X t) := fun t ht => by rw [xb ht]; exact pb t ht
  refine ⟨X, run, before, after, ?_⟩
  intro Y hy py
  have px := positive_denominator before after
  have left := common_prefix hi run hy px py
  have right := phase_unique run.right hy.right (left (right_mem_Icc.mpr lo))
    (fun t ht => px t ⟨lo.trans ht.1, ht.2⟩) (fun t ht => py t ⟨lo.trans ht.1, ht.2⟩)
    (field_lip L)
  exact fun _ ht => across (P := fun t => X t = Y t)
    (fun _ h => left h) (fun _ h => right h) _ ht

/-- Varying the new capacity cannot change the path up to and including τ. -/
theorem same_start {τ L M : ℝ} {X Y : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hX : LoadBounds τ L X) (hY : LoadBounds τ M Y) : EqOn X Y (Icc (0 : ℝ) τ) :=
  common_prefix (by linarith [hτ.2]) hX.run hY.run
    (positive_denominator hX.before hX.after) (positive_denominator hY.before hY.after)

end SAIF
