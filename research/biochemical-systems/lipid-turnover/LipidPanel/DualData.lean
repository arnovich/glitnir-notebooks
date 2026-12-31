import Mathlib.Tactic.NormNum
import LipidPanel.Dual
import LipidPanel.Rows

/-! # Comparing measured increments

The row numbers below are zero-based among the positive times in
each series. See Rows for feature labels and the original coordinates.
All observations derive from Bokinsky and van den Berg,
[Figshare version 1](https://doi.org/10.6084/m9.figshare.27302661.v1),
Figure 3.xlsx, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace LipidPanel.Dual

variable {α : Fin 10 → ℝ}

/-- The first-to-last intervals on the sheet labelled palmitoylate PL
conflict at seven percent. Feature 0 bounds the possible change of scale.
Features 1, 3 and 8 give incompatible comparisons between experiments. -/
theorem palmitoylate (a : Reduced 6 (factor 0.07) α oleA)
    (b : Reduced 4 (factor 0.07) α oleB) : False := by
  obtain ⟨V, W, A, _⟩ := prefixes a
  obtain ⟨P, Q, B, _⟩ := prefixes b
  obtain ⟨vt, wt, ap, ag⟩ := A 6 le_rfl
  obtain ⟨pt, qt, bp, bg⟩ := B 4 le_rfl
  obtain ⟨v, w⟩ := ap 0 (by decide)
  obtain ⟨p, q⟩ := bp 0 (by decide)
  have x := ag 0 6 (by decide) le_rfl
  have y := bg 0 4 (by decide) le_rfl
  have ax := x.pe 0
  have by₁ := y.pe 0
  have by₂ := y.pg 0
  norm_num [oleA, oleAInts, oleB, oleBInts, Integers.read, factor] at ax by₁ by₂
  have i := x.cross y 1 (Or.inl (by
    norm_num [oleA, oleAInts, Integers.read, factor]
    linarith only [ax, v]))
  have j := y.cross x 3 (Or.inl (by
    norm_num [oleB, oleBInts, Integers.read, factor]
    linarith only [by₁, p]))
  have l := y.cross x 8 (Or.inl (by
    norm_num [oleB, oleBInts, Integers.read, factor]
    linarith only [by₁, p]))
  norm_num [oleA, oleAInts, oleB, oleBInts, Integers.read, factor] at i j l
  linarith only [i, j, l, mul_le_mul_of_nonneg_right by₂ v, mul_le_mul_of_nonneg_right by₁ w,
    mul_le_mul_of_nonneg_right ax q, mul_nonneg v q, mul_nonneg v qt.le, mul_nonneg vt.le q,
    mul_pos vt qt, mul_nonneg p w, mul_nonneg p wt.le, mul_nonneg pt.le w, mul_pos pt wt]

/-- In cis-vaccenate A compare minutes 3, 5 and 41. In B use minutes
3, 4 and 13. The increments on these gaps cannot share fixed responses
at 4.8 percent error on the individual signals. -/
theorem cis (a : Reduced 6 (factor 0.048) α cisA)
    (b : Reduced 6 (factor 0.048) α cisB) : False := by
  obtain ⟨V, W, A, _⟩ := prefixes a
  obtain ⟨P, Q, B, _⟩ := prefixes b
  obtain ⟨vt, wt, ap, ag⟩ := A 6 le_rfl
  obtain ⟨pt, qt, bp, bg⟩ := B 3 (by decide)
  obtain ⟨v₀, w₀⟩ := ap 0 (by decide)
  obtain ⟨v₁, w₁⟩ := ap 1 (by decide)
  obtain ⟨p₀, q₀⟩ := bp 0 (by decide)
  obtain ⟨p₁, q₁⟩ := bp 1 (by decide)
  have x := ag 0 1 (by decide) (by decide)
  have y := ag 1 6 (by decide) le_rfl
  have z := ag 0 6 (by decide) le_rfl
  have r := bg 0 1 (by decide) (by decide)
  have s := bg 0 3 (by decide) le_rfl
  -- Monotonicity bounds the change of scale on each window.
  have x₁ := x.pe 1
  have y₀ := y.pe 0
  have y₃ := y.pg 3
  have z₁ := z.pe 1
  have r₃ := r.pe 3
  have r₂ := r.pg 2
  have s₃ := s.pe 3
  norm_num [cisA, cisAInts, cisB, cisBInts, Integers.read, factor] at x₁ y₀ y₃ z₁ r₃ r₂ s₃
  -- These scale comparisons fix the signs needed in Gap.cross.
  have c₁ := y.cross r 3 (Or.inl (by
    norm_num [cisA, cisAInts, Integers.read, factor]
    linarith only [y₀, v₁]))
  have c₂ := r.cross y 2 (Or.inr (by
    norm_num [cisA, cisAInts, Integers.read, factor]
    linarith only [y₃, w₁]))
  have c₃ := y.cross s 3 (Or.inl (by
    norm_num [cisA, cisAInts, Integers.read, factor]
    linarith only [y₀, v₁]))
  have c₄ := s.cross y 2 (Or.inr (by
    norm_num [cisA, cisAInts, Integers.read, factor]
    linarith only [y₃, w₁]))
  have c₅ := s.cross y 9 (Or.inl (by
    norm_num [cisB, cisBInts, Integers.read, factor]
    linarith only [s₃, p₀]))
  have c₆ := x.cross s 9 (Or.inl (by
    norm_num [cisA, cisAInts, Integers.read, factor]
    linarith only [x₁, v₀]))
  have c₇ := s.cross x 9 (Or.inl (by
    norm_num [cisB, cisBInts, Integers.read, factor]
    linarith only [s₃, p₀]))
  norm_num [cisA, cisAInts, cisB, cisBInts, Integers.read, factor] at c₁ c₂ c₃ c₄ c₅ c₆ c₇
  -- Each product of a PE scale and a PG scale enters linearly.
  linarith only [c₁, c₂, c₃, c₄, c₅, c₆, c₇,
    mul_le_mul_of_nonneg_right s₃ w₁, mul_le_mul_of_nonneg_right z₁ q₁,
    mul_le_mul_of_nonneg_right r₃ w₁, mul_le_mul_of_nonneg_right y₀ q₁,
    mul_le_mul_of_nonneg_right r₃ wt.le, mul_le_mul_of_nonneg_right r₂ v₁,
    mul_le_mul_of_nonneg_right x₁ qt.le, mul_le_mul_of_nonneg_right y₀ qt.le,
    mul_nonneg v₀ q₀, mul_nonneg v₀ q₁, mul_nonneg v₀ qt.le,
    mul_nonneg v₁ q₀, mul_nonneg v₁ q₁, mul_nonneg v₁ qt.le,
    mul_nonneg vt.le q₀, mul_nonneg vt.le q₁, mul_pos vt qt,
    mul_nonneg p₀ w₀, mul_nonneg p₀ w₁, mul_nonneg p₀ wt.le,
    mul_nonneg p₁ w₁, mul_nonneg p₁ wt.le,
    mul_nonneg pt.le w₀, mul_nonneg pt.le w₁, mul_pos pt wt]


/-- Palmitate A alone suffices at five percent. Compare minutes 1 to 2
and 2 to 20. The intermediate measurements at minutes 5 and 15 bound
the change in the PG scale over the latter interval. -/
theorem palm (a : Reduced 5 (factor 0.05) α palmA) : False := by
  obtain ⟨V, W, A, same⟩ := prefixes a
  obtain ⟨vt, wt, ap, ag⟩ := A 1 (by decide)
  obtain ⟨pt, qt, bp, bg⟩ := A 5 le_rfl
  obtain ⟨v, w⟩ := ap 0 (by decide)
  obtain ⟨p, q⟩ := bp 1 (by decide)
  have x := ag 0 1 (by decide) le_rfl
  have y := bg 1 5 (by decide) le_rfl
  have x₉ := x.pe 9
  have x₂ := x.pg 2
  have r := (bg 1 2 (by decide) (by decide)).pg 1
  have s := (bg 2 4 (by decide) (by decide)).pg 8
  have t := (bg 4 5 (by decide) le_rfl).pg 1
  norm_num [palmA, palmAInts, Integers.read, factor] at x₉ x₂ r s t
  have i := y.cross x 1 (Or.inr (by
    norm_num [palmA, palmAInts, Integers.read, factor]
    linarith only [x₂, w]))
  have j := x.cross y 3 (Or.inl (by
    norm_num [palmA, palmAInts, Integers.read, factor]
    linarith only [x₉, v]))
  norm_num [palmA, palmAInts, Integers.read, factor] at i j
  linarith only [i, j, same 1 5 1, mul_le_mul_of_nonneg_right x₉ qt.le,
    mul_le_mul_of_nonneg_right r v, mul_le_mul_of_nonneg_right s v,
    mul_le_mul_of_nonneg_right t v, mul_nonneg v q, mul_nonneg v qt.le, mul_nonneg p w,
    mul_pos vt qt, mul_nonneg pt.le w, mul_pos pt wt]


end LipidPanel.Dual
