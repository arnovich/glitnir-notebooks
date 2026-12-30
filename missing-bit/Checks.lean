import MissingBitNotebook

/-! # Checks on the specification and its endpoints -/

namespace MissingBit.Checks
open Set

/-- Instantiating the parameter and initial boxes prevents vacuous range tests. -/
noncomputable def examplePlant (k : ℝ) (hk : k ∈ Icc 0 (1 / 20)) : Plant where
  a := 1
  b := 1
  decay := 8
  rate := 1 / 20
  loss := 0
  burden := 1 / 5
  scale := 1
  power := 2
  k := k
  ha := by norm_num
  hb := by norm_num
  hdecay := by norm_num
  hrate := by norm_num
  hloss := by norm_num
  hburden := by norm_num
  hscale := by norm_num
  hpower := by norm_num
  hk := hk

noncomputable def startState : State := ![9 / 10, 1 / 10, 1, 1]

theorem initial : Initial startState := by constructor <;> norm_num [startState]

example (d m : ℝ) : removal (examplePlant 0 (by norm_num)) d m = d * m := by
  simp [removal, examplePlant]

example (d m K : ℝ) (hK : K ∈ Icc 20 22) :
    ∃ p : Plant, removal p d m = d * m / (1 + m / K) := by
  have h : 0 < K := by linarith [hK.1]
  refine ⟨examplePlant (1 / K)
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hK.1⟩, ?_⟩
  simp [removal, examplePlant, div_eq_mul_inv, mul_comm]

example (t : ℝ) : regulator t (24 / 25) = 72 / 5 ∧ regulator t (26 / 25) = 41 / 5 := by
  norm_num [regulator]

example (α τ : ℝ) : load α τ false τ = 0 ∧ load α τ true τ = α := by simp [load]

/-- Earliest arrival and smallest step, with the most saturated law. -/
example : ∃ v, Schedule v ∧ ∃ x,
    Run (examplePlant (1 / 20) (by norm_num)) (load (1881 / 2000) 1 true)
      (fixed v) startState x ∧ Band x 3 25 := by
  have h := Notebook.one_missing_bit (examplePlant (1 / 20) (by norm_num))
    startState initial (1881 / 2000) 1 (by norm_num) (by norm_num)
  obtain ⟨x, _, band, _, v, hv, run, _⟩ := (h.2.2.1 true).2
  exact ⟨v, hv, x, run, band⟩

/-- Latest arrival and largest step under the linear law. -/
example (v : ℝ → ℝ) (hv : Schedule v) :
    ∃ x y, Run (examplePlant 0 (by norm_num)) (load (101 / 100) 2 false) (fixed v) startState x ∧
      Run (examplePlant 0 (by norm_num)) (load (101 / 100) 2 true) (fixed v) startState y ∧
      ∃ t ∈ Icc (4 : ℝ) 7, x t 3 ∉ Icc (4 / 5) (6 / 5) ∨ y t 3 ∉ Icc (4 / 5) (6 / 5) := by
  have h := Notebook.one_missing_bit (examplePlant 0 (by norm_num)) startState initial
    (101 / 100) 2 (by norm_num) (by norm_num)
  obtain ⟨runs, fail⟩ := h.2.2.2 v hv
  obtain ⟨x, hx, _⟩ := runs false
  obtain ⟨y, hy, _⟩ := runs true
  exact ⟨x, y, hx, hy, fail x y hx hy⟩

/-- A nonintegral arrival, with both ends of the feedback guarantee included. -/
example (p : Plant) : ∃ x, Run p (load 1 (3 / 2) true) regulator startState x ∧
    x 3 3 ∈ Icc (4 / 5) (6 / 5) ∧ x 25 3 ∈ Icc (4 / 5) (6 / 5) := by
  have h := Notebook.one_missing_bit p startState initial 1 (3 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨x, hx, hb, _⟩ := (h.2.2.1 true).2
  exact ⟨x, hx, hb 3 (by norm_num), hb 25 (by norm_num)⟩

end MissingBit.Checks
