import LipidTurnoverNotebook

/-! # Exact comparisons and edge cases -/

namespace LipidTiming.Checks

-- The interval of permitted response errors is closed at both ends.
example : factor 0 = 1 ∧ factor 0.03 = 103/97 := by norm_num [factor]

-- Constant source, equal clocks or both reduce the trade factor to one.
example : trade 1 5 = 1 ∧ trade 8 1 = 1 ∧ trade 1 1 = 1 := by norm_num [trade]

-- A zero retention and a completely unchanged pool are outside
-- the domain of the constructive converse.
example : ¬ Prescribed 5 (fun _ => 0) := fun h => (lt_irrefl _) (h 0 (by decide)).1
example : ¬ Prescribed 5 (fun _ => 1) := fun h => (lt_irrefl _) (h 0 (by decide)).2

-- Exact fits exist at both a low and a high retained fraction.
example : Fits 5 1 2.312 2.312 palmA (fun _ => 0.01) ∧
    Fits 5 1 2.312 2.312 palmA (fun _ => 0.99) :=
  ⟨(Palm.ten (by intro t ht; norm_num)).2, (Palm.ten (by intro t ht; norm_num)).2⟩

-- The equality case fails even when rates are allowed to vanish.
example {D H : ℝ} {r : ℕ → ℝ} (hd : 1 ≤ D) (hh : 1 ≤ H)
    (tie : factor 0 * trade D H = Palm.cutoff) :
    ¬ Fits 5 (factor 0) D H palmA r :=
  fun fit => (ne_of_lt (Palm.lower le_rfl (by norm_num) hd hh fit)) tie.symm

-- At 2% error and D = 2 a ceiling H = 2.40 fails, H = 2.41 works.
example {r : ℕ → ℝ} (hr : Prescribed 5 r) :
    ¬ Fits 5 (factor 0.02) 2 2.40 palmA r ∧ Fits 5 (factor 0.02) 2 2.41 palmA r := by
  rw [Palm.sharp (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr,
    Palm.sharp (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr]
  constructor
  · exact not_lt.mpr (le_trans (by norm_num [factor,trade]) Palm.bounds.1.le)
  · exact Palm.bounds.2.trans_le (by norm_num [factor,trade])

example {r : ℕ → ℝ} : ¬ Fits 6 (factor 0.01) 1.5 1.5 (pullback dropOne cisB) r :=
  (Replication.cisB_check.mismatch r).1

-- The weaker panels still constrain the effective contribution factor.
example : ¬ Bounded 5 (factor 0.02) 1.088 (pullback dropOne palmA) := Limits.nine_two

example : ¬ Bounded 5 (factor 0.01) 1.04 (pullback five palmA) := Limits.five_one

end LipidTiming.Checks

namespace LipidPanel.Checks

/-! # Boundary and scope checks -/

open LipidPanel

/-- At zero error the two-sided and one-sided descriptions agree. -/
example {m x : Row (Fin 10)} {a b : Fin 10 → ℝ} :
    Within 0 a b m x ↔ Seen 1 a b m x := by
  simpa [factor] using (within_iff (a := a) (b := b) (m := m) (x := x)
    (show (0 : ℝ) < 1 by norm_num))

/-- The measured shares can include a common replacement from distinct starts. -/
example : Step (ι := Fin 1) ⟨fun _ => 1/5, fun _ => 1/3⟩
    ⟨fun _ => 1/2, fun _ => 1/2⟩ := by
  refine ⟨0, fun _ => 1/2, by norm_num, fun i => by norm_num, ?_, ?_⟩
  · norm_num
  · intro i
    norm_num

/-- Complete retention is allowed as well. -/
example (x : Row (Fin 10)) : Step x x := by
  refine ⟨1, fun _ => 0, by norm_num, fun _ => le_rfl, by simp, fun _ => ?_⟩
  simp

example : allowance 0.05 0.15 1 = 0.15 ∧ allowance 0.05 0.15 2 = 0.05 := by
  simp [allowance]

example : ¬ Joint id 0.0982 := joint.1 _ le_rfl
example : Joint id 0.1056 := joint.2
example : ¬ CommonErrors 0.0557 0.5 := weak_channel (by norm_num) le_rfl _
example : ¬ Pair 6 6 cisA cisB 0 := cisvaccenate.1 _ (by norm_num)

private def equalRows (_ : ℕ) : Integers := ⟨fun _ => 1, fun _ => 1⟩
private def unitPlan : Plan := ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩
private def testTrace : FlexPlan :=
  ⟨fun _ => 1, fun _ => 1, 2, fun _ => 3, fun t _ => 1+3*t, fun t _ => 1+2*t⟩

example : unitPlan.test equalRows (fun _ => 1) id 0 1 1 = true := by decide +kernel
example : unitPlan.test equalRows (fun _ => 0) id 1 1 1 = false := by decide +kernel
example : testTrace.test equalRows (fun _ => 1) id 1 1 4 = true := by decide +kernel
example : testTrace.test equalRows (fun _ => 1) id 1 1 3 = false := by decide +kernel
example : { testTrace with d := 0 }.test equalRows (fun _ => 1) id 1 1 4 = false := by
  decide +kernel
example : { testTrace with β := fun _ => 2 }.test equalRows (fun _ => 1) id 1 1 4 = false := by
  decide +kernel

/-- The second endpoint candidate is omitted when its denominator
vanishes. A nonpositive numerator cannot give a positive multiplier. -/
example : Screen.ratio 1 1 (fun i : Fin 2 => if i = 0 then 1 else 2)
    (fun _ => 2) 0 1 = 1 := by
  norm_num [Screen.ratio]

example : Screen.ratio 1 1 (fun _ : Fin 1 => 1) (fun _ => 1) 0 0 = 0 := by
  norm_num [Screen.ratio]

example : ¬ ∃ a b, Fits 5 (factor 0.0433) a b palmB := second_excludes _ le_rfl

/-- Simultaneous endpoints satisfy the cross-product test. Opposite
endpoints and a single complete-replacement endpoint do not. -/
example : CloseOdds 1.0117 0 0 ∧ CloseOdds 1.0117 1 1 ∧
    ¬ CloseOdds 1.0117 1 0 ∧ ¬ CloseOdds 1.0117 0 0.0001 := by
  norm_num [CloseOdds]

example : CloseOdds 1 0.3 0.3 ∧ ¬ CloseOdds 1 0.3 0.301 := by
  norm_num [CloseOdds]

example : ∃ a b, NearFits 5 (factor 0.0354) a b palmA 0.000001 := by
  obtain ⟨a, b, all⟩ := arbitrarily_close
  exact ⟨a, b, all _ (by norm_num)⟩

example {s r η : ℝ} (hs : 1 - η < s) (hs' : s ≤ 1) (hr : 1 - η < r)
    (hr' : r ≤ 1) : |s-r| < η := by
  rw [abs_lt]
  constructor <;> linarith

end LipidPanel.Checks

namespace LipidTurnover.Checks
open LipidTiming

/-- All five gaps can retain a common half. -/
example : Prescribed 5 (fun _ => 0.5) := by
  intro t ht
  norm_num

/-- At one percent error this includes very different interval retentions. -/
example : Fits 5 (factor 0.01) 2.25 2.25 palmA (fun _ => 0.01) ∧
    Fits 5 (factor 0.01) 2.25 2.25 palmA (fun _ => 0.99) :=
  ⟨(one_percent (by intro t ht; norm_num)).2, (one_percent (by intro t ht; norm_num)).2⟩

/-- The strict cutoff also applies at the largest covered error. -/
example {D H : ℝ} (hd : 1 ≤ D) (hh : 1 ≤ H)
    (tie : factor 0.03 * trade D H = Palm.cutoff) {r : ℕ → ℝ} :
    ¬ Fits 5 (factor 0.03) D H palmA r :=
  fun fit => (ne_of_lt (Palm.lower (by norm_num) le_rfl hd hh fit)) tie.symm

end LipidTurnover.Checks
