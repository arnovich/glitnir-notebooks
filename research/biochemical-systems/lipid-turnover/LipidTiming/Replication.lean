import LipidTiming.LimitsData

/-! # A common check applied separately to each series

The question here is whether all six series independently exclude
the same allowance. We keep the nine matched diacyl features other
than 14:0/17:1. This also excludes the ten-feature fit, since its
necessary inequalities hold on every subset. Each proof allows its
own responses and sample scales. The bounds and the short sets of
observations used below were chosen after inspecting the data.

Source for Rows is Figure 3.xlsx in Bokinsky and van den Berg,
[Figshare version 1](https://doi.org/10.6084/m9.figshare.27302661.v1),
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace LipidTiming.Replication
open Limits

/-- Two allowances on each of two panels. -/
structure Checked (n : ℕ) (m : ℕ → Row (Fin 10)) : Prop where
  nine_exact : ¬ Bounded n (factor 0) 1.11 (pullback dropOne m)
  nine_one : ¬ Bounded n (factor 0.01) 1.09 (pullback dropOne m)
  ten_exact : ¬ Bounded n (factor 0) 1.11 m
  ten_one : ¬ Bounded n (factor 0.01) 1.09 m

private theorem restrict {n : ℕ} {m : ℕ → Row (Fin 10)} {k D : ℝ} (h : Test n k D m) :
    Test n k D (pullback dropOne m) := by
  obtain ⟨a, b, v, w, pos, gap⟩ := h
  refine ⟨a ∘ dropOne, b ∘ dropOne, v, w, pos, ?_⟩
  intro i j ij jn
  have g := gap i j ij jn
  exact ⟨g.nonneg, fun l => g.positive (dropOne l), fun l => g.pe (dropOne l),
    fun l => g.pg (dropOne l), fun l => g.lower (dropOne l), fun l => g.upper (dropOne l)⟩

private theorem from_test {n : ℕ} {m : ℕ → Row (Fin 10)}
    (no : ¬ Test n (factor 0.01) 1.09 (pullback dropOne m)) : Checked n m := by
  have relax {ι : Type} [Fintype ι] {rows : ℕ → Row ι} (h : Bounded n (factor 0) 1.11 rows) :
      Test n (factor 0.01) 1.09 rows :=
    h.relaxed (by norm_num [factor]) (by norm_num) (by norm_num [factor])
      (by norm_num) (by norm_num [factor])
  exact ⟨fun h => no (relax h), fun h => no (h.diagnostic (by norm_num)),
    fun h => no (restrict (relax h)), fun h => no (restrict (h.diagnostic (by norm_num)))⟩

/-- The first series already has stronger individual exclusions. -/
theorem palmitateA : Checked 5 palmA :=
  ⟨fun h => nine_exact (h.weaken (by norm_num [factor]) le_rfl (by norm_num)),
   fun h => nine_one (h.weaken (by norm_num [factor]) le_rfl (by norm_num)),
   fun h => palm_exact (h.weaken (by norm_num [factor]) le_rfl (by norm_num)),
   fun h => palm_one (h.weaken (by norm_num [factor]) le_rfl (by norm_num))⟩

/-- Palmitate B, minutes 1, 2, 10 and 15. -/
theorem palmitateB : Checked 5 palmB := by
  apply from_test
  rintro ⟨a, b, v, w, pos, gap⟩
  obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
  have w₁ := (pos 1 (by decide)).2
  obtain ⟨v₃, w₃⟩ := pos 3 (by decide)
  have x := gap 0 1 (by decide) (by decide)
  have y := gap 1 3 (by decide) (by decide)
  have z := gap 3 4 (by decide) (by decide)
  have xe := x.pe 8
  have xg := x.pg 1
  have ye := y.pe 6
  have yg := y.pg 6
  have ze := z.pe 1
  have zg := z.pg 7
  norm_num [pullback, dropOne, Fin.succAbove, palmB, palmBInts, Integers.read, factor]
    at xe xg ye yg ze zg
  have c₁ := x.cross z 1 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, palmB, palmBInts, Integers.read, factor]
    linarith only [zg, w₃]))
  have c₂ := x.cross z 2 (Or.inl (by
    norm_num [pullback, dropOne, Fin.succAbove, palmB, palmBInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have c₃ := y.cross x 4 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, palmB, palmBInts, Integers.read, factor]
    linarith only [xg, w₀]))
  have c₄ := z.cross x 6 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, palmB, palmBInts, Integers.read, factor]
    linarith only [xg, w₀]))
  norm_num [pullback, dropOne, Fin.succAbove, palmB, palmBInts, Integers.read, factor]
    at c₁ c₂ c₃ c₄
  linarith only [c₁, c₂, c₃, c₄, mul_pos v₀ w₀,
    mul_le_mul_of_nonneg_right xe w₀.le, mul_le_mul_of_nonneg_right xe w₁.le,
    mul_le_mul_of_nonneg_right xe w₃.le, mul_le_mul_of_nonneg_right xg v₃.le,
    mul_le_mul_of_nonneg_right yg v₀.le, mul_nonneg (sub_nonneg.mpr ye) (sub_nonneg.mpr xg),
    mul_le_mul_of_nonneg_right ze w₀.le, mul_le_mul_of_nonneg_right zg v₀.le]

/-- The sheet labelled palmitoylate PL, series A, minutes 2, 3 and 7. -/
theorem palmitoleateA : Checked 6 oleA := by
  apply from_test
  rintro ⟨a, b, v, w, pos, gap⟩
  obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
  obtain ⟨v₁, w₁⟩ := pos 1 (by decide)
  have w₂ := (pos 2 (by decide)).2
  have x := gap 0 1 (by decide) (by decide)
  have y := gap 1 2 (by decide) (by decide)
  have xe := x.pe 0
  have xg := x.pg 0
  have ye := y.pe 1
  have yg := y.pg 2
  norm_num [pullback, dropOne, Fin.succAbove, oleA, oleAInts, Integers.read, factor] at xe xg ye yg
  have c := x.cross y 7 (Or.inl (by
    norm_num [pullback, dropOne, Fin.succAbove, oleA, oleAInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have d := y.cross x 2 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, oleA, oleAInts, Integers.read, factor]
    linarith only [xg, w₀]))
  norm_num [pullback, dropOne, Fin.succAbove, oleA, oleAInts, Integers.read, factor] at c d
  linarith only [c, d, mul_pos v₀ w₀,
    mul_le_mul_of_nonneg_right xg v₀.le, mul_le_mul_of_nonneg_right xe w₁.le,
    mul_le_mul_of_nonneg_right xg v₁.le, mul_le_mul_of_nonneg_right xe w₂.le,
    mul_le_mul_of_nonneg_right ye w₀.le, mul_le_mul_of_nonneg_right yg v₀.le]

/-- The sheet labelled palmitoylate PL, series B, minutes 1, 5, 16 and 41. -/
theorem palmitoleateB : Checked 4 oleB := by
  apply from_test
  rintro ⟨a, b, v, w, pos, gap⟩
  obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
  obtain ⟨v₂, w₂⟩ := pos 2 (by decide)
  have w₃ := (pos 3 (by decide)).2
  obtain ⟨v₄, w₄⟩ := pos 4 le_rfl
  have x := gap 0 2 (by decide) (by decide)
  have y := gap 2 3 (by decide) (by decide)
  have z := gap 3 4 (by decide) le_rfl
  have p := gap 0 3 (by decide) (by decide)
  have q := gap 0 4 (by decide) le_rfl
  have xe := x.pe 0
  have xg := x.pg 5
  have ye := y.pe 7
  have yg := y.pg 1
  have ze := z.pe 1
  have zg := z.pg 0
  have qg := q.pg 0
  have e := (gap 2 4 (by decide) le_rfl).pe 1
  norm_num [pullback, dropOne, Fin.succAbove, oleB, oleBInts, Integers.read, factor]
    at xe xg ye yg ze zg qg e
  have c := p.cross z 1 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, oleB, oleBInts, Integers.read, factor]
    linarith only [zg, w₃]))
  have d := q.cross y 7 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, oleB, oleBInts, Integers.read, factor]
    linarith only [yg, w₂]))
  have f := y.cross q 1 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, oleB, oleBInts, Integers.read, factor]
    linarith only [qg, w₀]))
  norm_num [pullback, dropOne, Fin.succAbove, oleB, oleBInts, Integers.read, factor] at c d f
  linarith only [c, d, f, mul_pos v₀ w₀,
    mul_le_mul_of_nonneg_right xg v₀.le, mul_le_mul_of_nonneg_right xg v₂.le,
    mul_le_mul_of_nonneg_right xe w₃.le, mul_le_mul_of_nonneg_right xe w₄.le,
    mul_le_mul_of_nonneg_right yg v₀.le, mul_le_mul_of_nonneg_right yg v₂.le,
    mul_le_mul_of_nonneg_right ye w₃.le, mul_le_mul_of_nonneg_right yg v₄.le,
    mul_le_mul_of_nonneg_right e w₀.le, mul_le_mul_of_nonneg_right ze w₀.le,
    mul_le_mul_of_nonneg_right zg v₀.le]

/-- Cis-vaccenate A, minutes 3, 5 and 18. -/
theorem cisA_check : Checked 6 cisA := by
  apply from_test
  rintro ⟨a, b, v, w, pos, gap⟩
  obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
  obtain ⟨v₁, w₁⟩ := pos 1 (by decide)
  have x := gap 0 1 (by decide) (by decide)
  have y := gap 1 4 (by decide) (by decide)
  have xe := x.pe 2
  have xg := x.pg 1
  have yg := y.pg 2
  norm_num [pullback, dropOne, Fin.succAbove, cisA, cisAInts, Integers.read, factor] at xe xg yg
  have c := x.cross y 1 (Or.inl (by
    norm_num [pullback, dropOne, Fin.succAbove, cisA, cisAInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have d := x.cross y 8 (Or.inl (by
    norm_num [pullback, dropOne, Fin.succAbove, cisA, cisAInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have f := y.cross x 0 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, cisA, cisAInts, Integers.read, factor]
    linarith only [xg, w₀]))
  have g := y.cross x 2 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, cisA, cisAInts, Integers.read, factor]
    linarith only [xg, w₀]))
  norm_num [pullback, dropOne, Fin.succAbove, cisA, cisAInts, Integers.read, factor] at c d f g
  linarith only [c, d, f, g, mul_pos v₀ w₀,
    mul_le_mul_of_nonneg_right xg v₀.le, mul_le_mul_of_nonneg_right xe w₁.le,
    mul_le_mul_of_nonneg_right xg v₁.le, mul_le_mul_of_nonneg_right yg v₀.le]

/-- Cis-vaccenate B, minutes 3, 4 and 41. -/
theorem cisB_check : Checked 6 cisB := by
  apply from_test
  rintro ⟨a, b, v, w, pos, gap⟩
  obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
  have w₁ := (pos 1 (by decide)).2
  have w₆ := (pos 6 le_rfl).2
  have x := gap 0 1 (by decide) (by decide)
  have y := gap 1 6 (by decide) le_rfl
  have xe := x.pe 2
  have xg := x.pg 1
  have ye := y.pe 0
  have yg := y.pg 0
  norm_num [pullback, dropOne, Fin.succAbove, cisB, cisBInts, Integers.read, factor] at xe xg ye yg
  have c := x.cross y 1 (Or.inl (by
    norm_num [pullback, dropOne, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have d := y.cross x 2 (Or.inr (by
    norm_num [pullback, dropOne, Fin.succAbove, cisB, cisBInts, Integers.read, factor]
    linarith only [xg, w₀]))
  norm_num [pullback, dropOne, Fin.succAbove, cisB, cisBInts, Integers.read, factor] at c d
  linarith only [c, d, mul_pos v₀ w₀,
    mul_le_mul_of_nonneg_right xe w₀.le, mul_le_mul_of_nonneg_right xg v₀.le,
    mul_le_mul_of_nonneg_right xe w₁.le, mul_le_mul_of_nonneg_right xe w₆.le,
    mul_le_mul_of_nonneg_right ye w₀.le, mul_le_mul_of_nonneg_right yg v₀.le]

/-- The two bounds hold for each individual series. No comparison
between instruments, treatment dates, or replicate calibrations enters. -/
theorem series :
    Checked 5 palmA ∧ Checked 5 palmB ∧ Checked 6 oleA ∧ Checked 4 oleB ∧
    Checked 6 cisA ∧ Checked 6 cisB :=
  ⟨palmitateA, palmitateB, palmitoleateA, palmitoleateB, cisA_check, cisB_check⟩

end LipidTiming.Replication
