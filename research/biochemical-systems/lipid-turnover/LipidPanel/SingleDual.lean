import LipidPanel.Contrast
import LipidPanel.Dual

/-! # Single-series comparisons with complete replacement allowed

Use one prefix ending at s and a second ending at t. The terminal
scale at each of these times is positive in its own prefix, which
keeps the comparison informative even if all old material disappears.

The observations in Rows derive from Bokinsky and van den Berg,
[Figshare version 1](https://doi.org/10.6084/m9.figshare.27302661.v1),
Figure 3.xlsx, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace LipidPanel.Dual
open Contrast

/-- Either keep all scales in the longer prefix or use the shorter
prefix and put a zero multiplier on earlier rows in gaps ending at t. -/
private theorem two_prefixes {ι : Type*} {n s t : ℕ} {k : ℝ} {α : ι → ℝ}
    {m : ℕ → Row ι} (fit : Reduced n k α m) (st : s < t) (ht : t ≤ n) :
    ∃ (v w : ℕ → ℝ) (p q r : ℝ), 0 < p ∧ 0 < q ∧ 0 ≤ r ∧ 0 < w s ∧
      (∀ i ≤ s, 0 ≤ v i ∧ 0 ≤ w i) ∧
      (∀ i j, i < j → j ≤ s → Gap k α (m i) (m j) (v i) (w i) (v j) (w j)) ∧
      ∀ i ≤ s, Gap k α (m i) (m t) (r * v i) (r * w i) p q := by
  obtain ⟨V, W, H, same⟩ := prefixes fit
  obtain ⟨p, q, pos, gaps⟩ := H t ht
  rcases (pos s st.le).2.eq_or_lt with reset | live
  · obtain ⟨_, ws, old, early⟩ := H s (st.le.trans ht)
    refine ⟨V s, W s, V t t, W t t, 0, p, q, le_rfl, ws, old, early, ?_⟩
    have e := same t s s
    rw [← reset, mul_zero] at e
    have z := (mul_eq_zero.mp e).resolve_right ws.ne'
    have g := gaps s t st le_rfl
    rw [z, ← reset] at g
    intro i _
    rw [zero_mul, zero_mul]
    exact ⟨fun j => by simpa using g.pe j, fun j => by simpa using g.pg j,
      fun j => by simpa using g.lower j, fun j => by simpa using g.upper j⟩
  · refine ⟨V t, W t, V t t, W t t, 1, p, q, zero_le_one, live,
      fun i hi => pos i (hi.trans st.le), fun i j ij hj => gaps i j ij (hj.trans st.le), ?_⟩
    intro i hi
    rw [one_mul, one_mul]
    exact gaps i t (hi.trans_lt st) le_rfl

private theorem mixed {x X y Y : ℝ} (a : x ≤ X) (b : y ≤ Y) : 0 ≤ (X - x) * (Y - y) :=
  mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)

/-- Palmitate A alone, omitting 14:0/17:1. Compare minutes 1, 2, 10 and 20.
The indices below use the compressed order of the nine remaining channels. -/
theorem palm_nine {α : Fin 9 → ℝ}
    (a : Reduced 5 (factor 0.032) α (pullback Contrast.omit palmA)) : False := by
  obtain ⟨v, w, p, q, r, hp, _, hr, ws, pos, early, late⟩ :=
    two_prefixes a (s := 3) (t := 5) (by decide) le_rfl
  obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
  have w₁ := (pos 1 (by decide)).2
  have x := early 0 1 (by decide) (by decide)
  have y := early 0 3 (by decide) le_rfl
  have z := early 1 3 (by decide) le_rfl
  have l := late 1 (by decide)
  have t := late 3 le_rfl
  have xe := x.pe 8
  have xg := x.pg 1
  have ye := y.pe 8
  have zg := z.pg 0
  have lg := l.pg 8
  have te := t.pe 1
  have tg := t.pg 8
  norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    at xe xg ye zg lg te tg
  have c₁ := x.cross l 1 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [lg, mul_nonneg hr w₁]))
  have c₂ := x.cross l 2 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have c₃ := x.cross t 1 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [tg, mul_nonneg hr ws.le]))
  have c₄ := x.cross t 2 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have c₅ := y.cross t 1 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [ye, v₀]))
  have c₆ := l.cross x 4 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w₀]))
  have c₇ := t.cross x 4 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w₀]))
  have c₈ := t.cross x 8 (Or.inr (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w₀]))
  have c₉ := t.cross y 8 (Or.inl (by
    norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    linarith only [te, mul_nonneg hr (pos 3 le_rfl).1]))
  norm_num [pullback, Contrast.omit, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
    at c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉
  linarith only [c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉,
    mul_le_mul_of_nonneg_right xe (mul_nonneg hr w₀),
    mul_le_mul_of_nonneg_right zg (mul_nonneg hr v₀),
    mul_nonneg hr (mixed ye xg), mixed te xg, mul_pos hp ws]

/-- Palmitate B alone, all ten channels. Compare minutes 2, 5, 10 and 15. -/
theorem palm_b {α : Fin 10 → ℝ} (b : Reduced 5 (factor 0.0433) α palmB) : False := by
  obtain ⟨v, w, p, q, r, hp, _, hr, ws, pos, early, late⟩ :=
    two_prefixes b (s := 3) (t := 4) (by decide) (by decide)
  obtain ⟨v₁, w₁⟩ := pos 1 (by decide)
  have w₂ := (pos 2 (by decide)).2
  have v₃ := (pos 3 le_rfl).1
  have x := early 1 2 (by decide) (by decide)
  have y := early 1 3 (by decide) le_rfl
  have l := late 2 (by decide)
  have t := late 3 le_rfl
  have xe := x.pe 1
  have xg := x.pg 0
  have ye := y.pe 1
  have yg := y.pg 7
  have lg := l.pg 1
  have te := t.pe 2
  have tg := t.pg 1
  norm_num [palmB, palmBInts, Integers.read, factor] at xe xg ye yg lg te tg
  have c₁ := x.cross t 0 (Or.inr (by
    norm_num [palmB, palmBInts, Integers.read, factor]
    linarith only [tg, mul_nonneg hr ws.le]))
  have c₂ := x.cross t 3 (Or.inl (by
    norm_num [palmB, palmBInts, Integers.read, factor]
    linarith only [xe, v₁]))
  have c₃ := y.cross l 7 (Or.inr (by
    norm_num [palmB, palmBInts, Integers.read, factor]
    linarith only [lg, mul_nonneg hr w₂]))
  have c₄ := y.cross t 2 (Or.inr (by
    norm_num [palmB, palmBInts, Integers.read, factor]
    linarith only [tg, mul_nonneg hr ws.le]))
  have c₅ := l.cross y 1 (Or.inr (by
    norm_num [palmB, palmBInts, Integers.read, factor]
    linarith only [yg, w₁]))
  have c₆ := t.cross x 1 (Or.inl (by
    norm_num [palmB, palmBInts, Integers.read, factor]
    linarith only [te, mul_nonneg hr v₃]))
  have c₇ := t.cross y 1 (Or.inl (by
    norm_num [palmB, palmBInts, Integers.read, factor]
    linarith only [te, mul_nonneg hr v₃]))
  norm_num [palmB, palmBInts, Integers.read, factor] at c₁ c₂ c₃ c₄ c₅ c₆ c₇
  linarith only [c₁, c₂, c₃, c₄, c₅, c₆, c₇,
    mul_le_mul_of_nonneg_right xe (mul_nonneg hr w₁),
    mul_le_mul_of_nonneg_right xe (mul_nonneg hr ws.le),
    mul_le_mul_of_nonneg_right ye (mul_nonneg hr ws.le),
    mul_le_mul_of_nonneg_right tg v₁,
    mul_nonneg hr (mixed ye yg), mixed te xg, mixed te yg, mul_pos hp ws]

end LipidPanel.Dual
