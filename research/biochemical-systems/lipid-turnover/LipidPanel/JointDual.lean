import LipidPanel.Contrast
import LipidPanel.Dual

/-! # A shared calibration across treatments

A feature response used in both treatments can be eliminated by
comparing their increments. There is no shared row scale, history,
or time grid. A conflict between two of the six series already rules
out one calibration for the full set.

Source for the transformed observations in Rows is Bokinsky and
van den Berg, [Figshare version 1](https://doi.org/10.6084/m9.figshare.27302661.v1),
Figure 3.xlsx, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace LipidPanel.Dual
open Contrast

/-- At 9.82 percent error, three observations in palmitate A
(minutes 1, 2 and 15) conflict with the endpoints in palmitoylate A
(minutes 2 and 50). All indices refer to the original ten channels. -/
theorem joint {α : Fin 10 → ℝ} (a : Reduced 5 (factor 0.0982) α palmA)
    (b : Reduced 6 (factor 0.0982) α oleA) : False := by
  obtain ⟨V, W, A, _⟩ := prefixes a
  obtain ⟨P, Q, B, _⟩ := prefixes b
  obtain ⟨vt, wt, ap, ag⟩ := A 4 (by decide)
  obtain ⟨pt, qt, bp, bg⟩ := B 6 le_rfl
  obtain ⟨v₀, w₀⟩ := ap 0 (by decide)
  obtain ⟨v₁, w₁⟩ := ap 1 (by decide)
  obtain ⟨p, q⟩ := bp 0 (by decide)
  have x := ag 0 1 (by decide) (by decide)
  have y := ag 0 4 (by decide) le_rfl
  have z := ag 1 4 (by decide) le_rfl
  have g := bg 0 6 (by decide) le_rfl
  have x₉ := x.pe 9
  have y₇ := y.pe 7
  have z₁ := z.pg 1
  have g₀ := g.pe 0
  have g₁ := g.pg 1
  norm_num [palmA, palmAInts, oleA, oleAInts, Integers.read, factor] at x₉ y₇ z₁ g₀ g₁
  -- In the second experiment the PG lower endpoints for 3 and 0
  -- and the PE lower endpoint for 1 are all nonnegative.
  have i := x.cross g 3 (Or.inr (by
    norm_num [oleA, oleAInts, Integers.read, factor]
    linarith only [g₁, q]))
  have j := y.cross g 3 (Or.inr (by
    norm_num [oleA, oleAInts, Integers.read, factor]
    linarith only [g₁, q]))
  have l := z.cross g 0 (Or.inr (by
    norm_num [oleA, oleAInts, Integers.read, factor]
    linarith only [g₁, q]))
  have r := g.cross x 1 (Or.inl (by
    norm_num [oleA, oleAInts, Integers.read, factor]
    linarith only [g₀, p]))
  have s := g.cross y 1 (Or.inl (by
    norm_num [oleA, oleAInts, Integers.read, factor]
    linarith only [g₀, p]))
  norm_num [palmA, palmAInts, oleA, oleAInts, Integers.read, factor] at i j l r s
  linarith only [i, j, l, r, s,
    mul_le_mul_of_nonneg_right x₉ q, mul_le_mul_of_nonneg_right x₉ qt.le,
    mul_le_mul_of_nonneg_right y₇ q, mul_le_mul_of_nonneg_right z₁ p,
    mul_le_mul_of_nonneg_right g₀ w₁,
    mul_nonneg v₁ q, mul_nonneg p w₀, mul_pos vt qt, mul_pos pt wt]

/-- Upper bounds on two additions have a nonnegative product. -/
private theorem product_bound {x X y Y : ℝ} (a : x ≤ X) (b : y ≤ Y) :
    0 ≤ (X - x) * (Y - y) :=
  mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)

/-- After removing 14:0/17:1, the B series of palmitoylate and
cis-vaccenate still conflict at 5.57 percent error. The feature indices
below use the compressed order of the nine remaining channels. -/
theorem joint_nine {α : Fin 9 → ℝ}
    (a : Reduced 4 (factor 0.0557) α (pullback Contrast.omit oleB))
    (b : Reduced 6 (factor 0.0557) α (pullback Contrast.omit cisB)) : False := by
  obtain ⟨V, W, A, _⟩ := prefixes a
  obtain ⟨P, Q, B, _⟩ := prefixes b
  obtain ⟨vt, wt, ap, ag⟩ := A 4 le_rfl
  obtain ⟨pt, qt, bp, bg⟩ := B 6 le_rfl
  obtain ⟨v₁, w₁⟩ := ap 1 (by decide)
  obtain ⟨p₀, q₀⟩ := bp 0 (by decide)
  obtain ⟨p₁, q₁⟩ := bp 1 (by decide)
  have x := ag 1 2 (by decide) (by decide)
  have y := ag 1 3 (by decide) (by decide)
  have z := ag 1 4 (by decide) le_rfl
  have l := ag 2 3 (by decide) (by decide)
  have t := ag 3 4 (by decide) le_rfl
  have r := bg 0 1 (by decide) (by decide)
  have s := bg 0 6 (by decide) le_rfl
  have u := bg 1 6 (by decide) le_rfl
  have xg := x.pg 4
  have ye := y.pe 8
  have ze := z.pe 1
  have zg := z.pg 0
  have le := l.pe 7
  have lg := l.pg 1
  have tg := t.pg 0
  have re := r.pe 2
  have rg := r.pg 1
  have se := s.pe 0
  have sg := s.pg 0
  have ue := u.pe 0
  have ug := u.pg 0
  norm_num [pullback, Contrast.omit, Fin.succAbove, oleB, oleBInts, Integers.read, factor]
    at xg ye ze zg le lg tg
  norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    at re rg se sg ue ug
  -- A lower endpoint with known sign suffices in each comparison.
  have c₁ := x.cross r 2 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [rg, q₀]))
  have c₂ := z.cross r 2 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [rg, q₀]))
  have c₃ := z.cross u 4 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, oleB, oleBInts, Integers.read, factor]
    linarith only [ze, v₁]))
  have c₄ := l.cross s 1 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [sg, q₀]))
  have c₅ := t.cross r 2 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [rg, q₀]))
  have c₆ := s.cross x 1 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [se, p₀]))
  have c₇ := s.cross z 1 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [se, p₀]))
  have c₈ := s.cross l 8 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [se, p₀]))
  have c₉ := s.cross t 1 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [se, p₀]))
  norm_num [pullback, Contrast.omit, Fin.succAbove, oleB, oleBInts, cisB, cisBInts,
    Integers.read, factor] at c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉
  -- Products of PE and PG scales enter linearly, including in the
  -- bounds formed by multiplying two nonnegative upper endpoints.
  linarith only [c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉,
    mul_le_mul_of_nonneg_right xg p₁, mul_le_mul_of_nonneg_right tg p₁,
    mul_le_mul_of_nonneg_right rg v₁, mul_le_mul_of_nonneg_right ue w₁,
    mul_le_mul_of_nonneg_right ug vt.le,
    product_bound ye ug, product_bound ze ug, product_bound le ug,
    product_bound re xg, product_bound re lg, product_bound re tg,
    product_bound se xg, product_bound se zg, product_bound se lg, product_bound se tg,
    mul_pos vt qt, mul_pos pt wt]

/-- Even on the five larger channels, palmitate A (minutes 2, 15)
and cis-vaccenate B (minutes 3, 4, 13, 18) cannot share the same
calibration at 2.4 percent error under common replacement.
Feature indices use the order in Contrast.five. -/
theorem joint_five {α : Fin 5 → ℝ}
    (a : Reduced 5 (factor 0.024) α (pullback Contrast.five palmA))
    (b : Reduced 6 (factor 0.024) α (pullback Contrast.five cisB)) : False := by
  obtain ⟨V, W, A, _⟩ := prefixes a
  obtain ⟨P, Q, B, _⟩ := prefixes b
  obtain ⟨vt, wt, ap, ag⟩ := A 4 (by decide)
  obtain ⟨pt, qt, bp, bg⟩ := B 4 (by decide)
  obtain ⟨v, w⟩ := ap 1 (by decide)
  obtain ⟨p, q⟩ := bp 0 (by decide)
  have x := ag 1 4 (by decide) le_rfl
  have r := bg 0 1 (by decide) (by decide)
  have s := bg 0 3 (by decide) (by decide)
  have t := bg 0 4 (by decide) le_rfl
  have u := bg 1 4 (by decide) le_rfl
  have l := bg 3 4 (by decide) le_rfl
  have xe := x.pe 3
  have xg := x.pg 4
  have re := r.pe 0
  have rg := r.pg 1
  have se := s.pe 0
  have te := t.pe 0
  have lg := l.pg 0
  norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor] at xe xg
  norm_num [pullback, Contrast.five, cisB, cisBInts, Integers.read, factor] at re rg se te lg
  -- The same palmitate interval constrains five cis-vaccenate intervals.
  have c₁ := x.cross r 0 (Or.inl (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xe, v]))
  have c₂ := x.cross r 4 (Or.inl (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xe, v]))
  have c₃ := x.cross t 4 (Or.inl (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xe, v]))
  have c₄ := x.cross l 4 (Or.inl (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xe, v]))
  have c₅ := r.cross x 1 (Or.inr (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w]))
  have c₆ := s.cross x 1 (Or.inr (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w]))
  have c₇ := t.cross x 1 (Or.inr (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w]))
  have c₈ := t.cross x 3 (Or.inl (by
    norm_num [pullback, Contrast.five, cisB, cisBInts, Integers.read, factor]
    linarith only [te, p]))
  have c₉ := u.cross x 0 (Or.inr (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w]))
  have c₁₀ := l.cross x 0 (Or.inr (by
    norm_num [pullback, Contrast.five, palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w]))
  norm_num [pullback, Contrast.five, palmA, palmAInts, cisB, cisBInts,
    Integers.read, factor] at c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
  linarith only [c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀,
    mul_le_mul_of_nonneg_right xe q, mul_le_mul_of_nonneg_right rg v,
    mul_le_mul_of_nonneg_right re wt.le, product_bound xe lg,
    product_bound re xg, product_bound se xg, mul_pos vt qt, mul_pos pt wt]

end LipidPanel.Dual
