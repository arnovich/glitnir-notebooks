import Mathlib.Tactic.NormNum
import LipidTiming.Limits
import LipidTiming.Rows

/-! # Bounds for the first palmitate series

Compare the gap from minute 1 to 2 with the gap from minute 2 to 20.
Some middle readings also constrain the row scales. All observations
are from Figure 3.xlsx in Bokinsky and van den Berg,
[Figshare version 1](https://doi.org/10.6084/m9.figshare.27302661.v1),
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace LipidTiming.Limits
noncomputable section

-- Together these express a ratio of two PE-to-PG contrasts.
private def numerator : ℝ :=
  (palmA 1).pe 3 * (palmA 1).pg 1 * (palmA 5).pg 3 * (palmA 5).pe 1

private def denominator : ℝ :=
  (palmA 1).pg 3 * (palmA 1).pe 1 * (palmA 5).pe 3 * (palmA 5).pg 1

/-- At the largest error considered, the endpoint test alone forces
a strict fourth-power inequality. The interval on E² bounds auxiliary
terms only. We keep the exact coefficient on the last comparison. -/
private theorem critical {E : ℝ} (low : 1.2922 ≤ E)
    (bound : (factor 0.03 * E)^4 * denominator ≤ numerator)
    (test : Test 5 (factor 0.03) E palmA) : False := by
  norm_num [denominator, numerator, palmA, palmAInts, Integers.read, factor] at bound
  have lo : 1.669 ≤ E^2 := by
    linarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1.2922) low]
  have hi : E^2 ≤ 1.67 := by
    by_contra! h
    linarith only [bound, mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1.67) h.le]
  have lo₄ : 1.669^2 ≤ E^4 := by
    linarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1.669) lo]
  have hi₄ : E^4 ≤ 1.67^2 := by
    linarith only [mul_self_le_mul_self (sq_nonneg E) hi]
  obtain ⟨a, b, v, w, pos, gap⟩ := test
  obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
  obtain ⟨v₁, w₁⟩ := pos 1 (by decide)
  obtain ⟨v₅, w₅⟩ := pos 5 le_rfl
  have x := gap 0 1 (by decide) (by decide)
  have y := gap 1 5 (by decide) le_rfl
  have xe := x.pe 9
  have xg := x.pg 2
  have pe := (gap 0 5 (by decide) le_rfl).pe 2
  have g₁ := (gap 1 2 (by decide) (by decide)).pg 1
  have g₂ := (gap 2 4 (by decide) (by decide)).pg 8
  have g₃ := (gap 4 5 (by decide) le_rfl).pg 1
  norm_num [palmA, palmAInts, Integers.read, factor] at xe xg pe g₁ g₂ g₃
  have c := x.cross y 3 (Or.inl (by
    norm_num [palmA, palmAInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have d := y.cross x 1 (Or.inr (by
    norm_num [palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w₀]))
  norm_num [palmA, palmAInts, Integers.read, factor] at c d
  -- Multiply one comparison by E². The coefficients of v₁ w₅
  -- now cancel, leaving a term in E⁴ v₅ w₁ governed by the bound.
  linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg E), d,
    mul_le_mul_of_nonneg_right bound (mul_pos v₅ w₁).le,
    mul_le_mul_of_nonneg_right hi (mul_pos v₀ w₁).le,
    mul_le_mul_of_nonneg_right lo (mul_pos v₀ w₅).le,
    mul_le_mul_of_nonneg_right hi₄ (mul_pos v₁ w₀).le,
    mul_le_mul_of_nonneg_right lo (mul_pos v₁ w₁).le,
    mul_le_mul_of_nonneg_right lo₄ (mul_pos v₁ w₁).le,
    mul_le_mul_of_nonneg_right lo₄ (mul_pos v₅ w₀).le,
    mul_le_mul_of_nonneg_right xe w₁.le, mul_le_mul_of_nonneg_right xg v₁.le,
    mul_le_mul_of_nonneg_right xg v₀.le, mul_le_mul_of_nonneg_right pe w₀.le,
    mul_le_mul_of_nonneg_right g₁ v₀.le, mul_le_mul_of_nonneg_right g₂ v₀.le,
    mul_le_mul_of_nonneg_right g₃ v₀.le, mul_pos v₀ w₀]

/-- For every error through three percent, k·D must strictly exceed
the fourth root of a single observed contrast. The feature indices
3 and 1 denote 16:0/16:0 and 14:0/17:1. The row indices 1 and 5
denote minutes 2 and 20. -/
theorem palm_bound {k D : ℝ} (hk : 0 < k) (hK : k ≤ factor 0.03) (hd : 0 ≤ D)
    (fit : Bounded 5 k D palmA) :
    (palmA 1).pe 3 * (palmA 1).pg 1 * (palmA 5).pg 3 * (palmA 5).pe 1 <
      (k * D)^4 * ((palmA 1).pg 3 * (palmA 1).pe 1 * (palmA 5).pe 3 * (palmA 5).pg 1) := by
  by_contra! h
  -- Raise k to its ceiling. Keep k·D unchanged unless it falls below
  -- the small interval of interest, in which case we raise it too.
  let E := max (k * D / factor 0.03) 1.2922
  have hp := hk.trans_le hK
  have low : 1.2922 ≤ E := le_max_right _ _
  have prod : k * D ≤ factor 0.03 * E := (div_le_iff₀' hp).mp (le_max_left _ _)
  have he : 0 ≤ E := (by norm_num : (0 : ℝ) ≤ 1.2922).trans low
  apply critical low _ (fit.relaxed hk hd hK he prod)
  rcases max_choice (k * D / factor 0.03) 1.2922 with eq | eq
  · change E = _ at eq
    rw [eq, mul_div_cancel₀ _ hp.ne']
    exact h
  · change E = _ at eq
    rw [eq]
    norm_num [numerator, denominator, palmA, palmAInts, Integers.read, factor]

/-- A rounded lower bound on the same product. -/
theorem palm_product {k D : ℝ} (hk : 0 < k) (hK : k ≤ factor 0.03) (hd : 0 ≤ D)
    (fit : Bounded 5 k D palmA) : 1.372158 < k * D := by
  have h := palm_bound hk hK hd fit
  by_contra! upper
  have q := pow_le_pow_left₀ (mul_nonneg hk.le hd) upper 4
  norm_num [palmA, palmAInts, Integers.read] at h
  linarith only [q, h]

theorem palm_exact : ¬ Bounded 5 (factor 0) 1.37 palmA := by
  intro fit
  have h := palm_product (by norm_num [factor]) (by norm_num [factor]) (by norm_num) fit
  norm_num [factor] at h

theorem palm_one : ¬ Bounded 5 (factor 0.01) 1.34 palmA := by
  intro fit
  have h := palm_product (by norm_num [factor]) (by norm_num [factor]) (by norm_num) fit
  norm_num [factor] at h

theorem palm_two : ¬ Bounded 5 (factor 0.02) 1.31 palmA := by
  intro fit
  have h := palm_product (by norm_num [factor]) (by norm_num [factor]) (by norm_num) fit
  norm_num [factor] at h

/-- After dropping 14:0/17:1, the same comparisons work at three
different allowances. Feature numbers below index the remaining nine. -/
private theorem nine_test {ε E : ℝ}
    (choices : (ε = 0 ∧ E = 1.1525) ∨ (ε = 0.01 ∧ E = 1.12) ∨ (ε = 0.02 ∧ E = 1.088)) :
    ¬ Bounded 5 (factor ε) E (pullback dropOne palmA) := by
  intro fit
  rcases choices with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals
    obtain ⟨a, b, v, w, pos, gap⟩ := fit.diagnostic (by norm_num)
    obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
    have w₁ := (pos 1 (by decide)).2
    have w₅ := (pos 5 le_rfl).2
    have x := gap 0 1 (by decide) (by decide)
    have y := gap 1 5 (by decide) le_rfl
    have xe := x.pe 8
    have xg := x.pg 1
    have yg := y.pg 8
    norm_num [pullback, dropOne, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
      at xe xg yg
    have c₁ := x.cross y 1 (Or.inl (by
      norm_num [pullback, dropOne, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
      linarith only [xe, v₀]))
    have c₂ := x.cross y 2 (Or.inl (by
      norm_num [pullback, dropOne, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
      linarith only [xe, v₀]))
    have c₃ := y.cross x 4 (Or.inr (by
      norm_num [pullback, dropOne, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
      linarith only [xg, w₀]))
    have c₄ := y.cross x 8 (Or.inr (by
      norm_num [pullback, dropOne, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
      linarith only [xg, w₀]))
    norm_num [pullback, dropOne, Fin.succAbove, palmA, palmAInts, Integers.read, factor]
      at c₁ c₂ c₃ c₄
    linarith only [c₁, c₂, c₃, c₄, mul_pos v₀ w₀,
      mul_le_mul_of_nonneg_right xe w₀.le, mul_le_mul_of_nonneg_right xe w₁.le,
      mul_le_mul_of_nonneg_right xe w₅.le, mul_le_mul_of_nonneg_right xg v₀.le,
      mul_le_mul_of_nonneg_right yg v₀.le]

theorem nine_precise : ¬ Bounded 5 (factor 0) 1.1525 (pullback dropOne palmA) :=
  nine_test (Or.inl ⟨rfl, rfl⟩)

theorem nine_exact : ¬ Bounded 5 (factor 0) 1.15 (pullback dropOne palmA) :=
  fun h => nine_precise (h.weaken (by norm_num [factor]) le_rfl (by norm_num))

theorem nine_one : ¬ Bounded 5 (factor 0.01) 1.12 (pullback dropOne palmA) :=
  nine_test (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem nine_two : ¬ Bounded 5 (factor 0.02) 1.088 (pullback dropOne palmA) :=
  nine_test (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- For the five-label panel include minute 10 as well. Index 4 is
18:1/18:1 and is compared in the reverse direction to indices 0, 1, 3. -/
private theorem five_test {ε E : ℝ}
    (choices : (ε = 0 ∧ E = 1.0987) ∨ (ε = 0.01 ∧ E = 1.04)) :
    ¬ Bounded 5 (factor ε) E (pullback five palmA) := by
  intro fit
  rcases choices with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals
    obtain ⟨a, b, v, w, pos, gap⟩ := fit.diagnostic (by norm_num)
    obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
    have w₁ := (pos 1 (by decide)).2
    have w₃ := (pos 3 (by decide)).2
    have x := gap 0 1 (by decide) (by decide)
    have y := gap 1 3 (by decide) (by decide)
    have z := gap 1 5 (by decide) le_rfl
    have t := gap 3 5 (by decide) le_rfl
    have xe := x.pe 4
    have xg := x.pg 3
    have ye := y.pe 3
    have yg := y.pg 4
    have zg := z.pg 4
    have pg := (gap 0 3 (by decide) (by decide)).pg 3
    norm_num [pullback, five, palmA, palmAInts, Integers.read, factor] at xe xg ye yg zg pg
    have c₁ := x.cross y 0 (Or.inl (by
      norm_num [pullback, five, palmA, palmAInts, Integers.read, factor]
      linarith only [xe, v₀]))
    have c₂ := x.cross y 3 (Or.inl (by
      norm_num [pullback, five, palmA, palmAInts, Integers.read, factor]
      linarith only [xe, v₀]))
    have c₃ := x.cross z 0 (Or.inl (by
      norm_num [pullback, five, palmA, palmAInts, Integers.read, factor]
      linarith only [xe, v₀]))
    have c₄ := x.cross z 3 (Or.inl (by
      norm_num [pullback, five, palmA, palmAInts, Integers.read, factor]
      linarith only [xe, v₀]))
    have c₅ := x.cross t 1 (Or.inl (by
      norm_num [pullback, five, palmA, palmAInts, Integers.read, factor]
      linarith only [xe, v₀]))
    have c₆ := z.cross x 4 (Or.inr (by
      norm_num [pullback, five, palmA, palmAInts, Integers.read, factor]
      linarith only [xg, w₀]))
    have c₇ := t.cross x 4 (Or.inr (by
      norm_num [pullback, five, palmA, palmAInts, Integers.read, factor]
      linarith only [xg, w₀]))
    norm_num [pullback, five, palmA, palmAInts, Integers.read, factor] at c₁ c₂ c₃ c₄ c₅ c₆ c₇
    linarith only [c₁, c₂, c₃, c₄, c₅, c₆, c₇, mul_pos v₀ w₀,
      mul_le_mul_of_nonneg_right xe w₀.le, mul_le_mul_of_nonneg_right xe w₁.le,
      mul_le_mul_of_nonneg_right xe w₃.le, mul_le_mul_of_nonneg_right ye w₀.le,
      mul_le_mul_of_nonneg_right pg v₀.le, mul_le_mul_of_nonneg_right yg v₀.le,
      mul_le_mul_of_nonneg_right zg v₀.le]

theorem five_exact : ¬ Bounded 5 (factor 0) 1.0987 (pullback five palmA) :=
  five_test (Or.inl ⟨rfl, rfl⟩)

theorem five_one : ¬ Bounded 5 (factor 0.01) 1.04 (pullback five palmA) :=
  five_test (Or.inr ⟨rfl, rfl⟩)

end
end LipidTiming.Limits
