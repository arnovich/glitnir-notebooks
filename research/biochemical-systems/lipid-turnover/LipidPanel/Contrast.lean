import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LipidPanel.Rows

/-! # Signed contrasts across channels

Consider a weighted sum of two feature signals measured against a
reference signal. If the sum starts below the reference and ends above
it, then the material added in this gap must exhibit the same strict
ordering as the endpoint. This comparison tolerates arbitrary common
row scales. It still works after a complete replacement.

Two comparisons limit the relative gains. A further pair of opposite
changes contradicts those limits. The comparisons may involve distinct
time series when the calibration is shared. Each numerical example
gives an exclusion at its stated tolerance. None assumes that the
weights were chosen before examining the data.
-/

namespace LipidPanel.Contrast
noncomputable section

variable {ι κ : Type*} {n s t : ℕ} {k : ℝ} {α : ι → ℝ} {m : ℕ → Row ι}

/-- Read any subpanel, retaining the original time grid. -/
def pullback (e : κ → ι) (m : ℕ → Row ι) (t : ℕ) : Row κ :=
  ⟨fun i => (m t).pe (e i), fun i => (m t).pg (e i)⟩

theorem restrict (e : κ → ι) (fit : Reduced n k α m) :
    Reduced n k (α ∘ e) (pullback e m) := by
  obtain ⟨hk, pos, x, read, step⟩ := fit
  refine ⟨hk, fun i => pos (e i), pullback e x, ?_, ?_⟩
  · intro j hj
    obtain ⟨p, v, w, hv, hw, bounds⟩ := read j hj
    exact ⟨fun i => p (e i), v, w, hv, hw, fun i => bounds (e i)⟩
  · intro j hj
    rcases step j hj with h | h
    · exact Or.inl (fun i => h (e i))
    · exact Or.inr (fun i => h (e i))

/-- Skip the second feature, labelled 14:0/17:1. -/
def «omit» (r : Fin 9) : Fin 10 := (1 : Fin 10).succAbove r

/-- The five shared labels containing only 16:0, 16:1 and 18:1. -/
def five : Fin 5 → Fin 10 := ![3, 4, 6, 7, 9]

private theorem across {x : ℕ → Row ι}
    (step : ∀ u, u < n → AddOrReset (x u) (x (u+1)))
    (hs : s ≤ t) (ht : t ≤ n) : AddOrReset (x s) (x t) := by
  induction t, hs using Nat.le_induction with
  | base => exact Or.inl (fun _ => ⟨le_rfl, by simp⟩)
  | succ u _ ih =>
    rcases step u ht with add | reset
    · rcases ih (Nat.le_of_succ_le ht) with prev | reset
      · left
        intro i
        exact ⟨(prev i).1.trans (add i).1, by linarith only [(prev i).2, (add i).2]⟩
      · right
        intro i
        linarith only [reset i, (add i).2]
    · exact Or.inr reset

/-- Admissible true readings after a single change of scale. -/
def Scaled (k : ℝ) (a x : ι → ℝ) : Prop :=
  ∃ v : ℝ, 0 < v ∧ ∀ i, v * a i ≤ x i ∧ x i ≤ k * (v * a i)

/-- The retained part may be zero. In that case the terminal reading
itself gives the added amount. -/
def Added (k : ℝ) (a b d : ι → ℝ) : Prop :=
  ∃ (x y : ι → ℝ) (r : ℝ), Scaled k a x ∧ Scaled k b y ∧
    0 ≤ r ∧ ∀ i, d i = y i - r * x i

/-- The additions in PG signal units are d. In PE units they are α d. -/
theorem additions (fit : Reduced n k α m) (hs : s ≤ t) (ht : t ≤ n) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧
      Added k (m s).pe (m t).pe (fun i => α i * d i) ∧
      Added k (m s).pg (m t).pg d := by
  obtain ⟨_, pos, x, read, step⟩ := fit
  have observed (u : ℕ) (hu : u ≤ n) :
      Scaled k (m u).pe (x u).pe ∧
      Scaled k (m u).pg (fun i => (x u).pg i / α i) := by
    obtain ⟨_, v, w, hv, hw, bounds⟩ := read u hu
    refine ⟨⟨v, hv, fun i => (bounds i).1⟩, w, hw, ?_⟩
    intro i
    rw [le_div_iff₀' (pos i), div_le_iff₀' (pos i), mul_left_comm (α i) k]
    exact (bounds i).2
  obtain ⟨r, hr, h⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ i,
      0 ≤ (x t).pg i - r * (x s).pg i ∧
      (x t).pg i - r * (x s).pg i = (x t).pe i - r * (x s).pe i := by
    rcases across step hs ht with add | reset
    · refine ⟨1, zero_le_one, ?_⟩
      intro i
      rw [one_mul, one_mul, ← (add i).2]
      exact ⟨sub_nonneg.mpr (add i).1, rfl⟩
    · refine ⟨0, le_rfl, ?_⟩
      intro i
      rw [zero_mul, zero_mul, sub_zero, sub_zero, reset i]
      exact ⟨((read t ht).1 i).2.le, rfl⟩
  obtain ⟨pe, pg⟩ := observed s (hs.trans ht)
  obtain ⟨pe', pg'⟩ := observed t ht
  refine ⟨fun i => ((x t).pg i - r * (x s).pg i) / α i,
    fun i => div_nonneg (h i).1 (pos i).le,
    ⟨_, _, r, pe, pe', hr, ?_⟩, _, _, r, pg, pg', hr, ?_⟩
  · intro i
    dsimp only
    rw [mul_div_cancel₀ _ (pos i).ne', (h i).2]
  · intro i
    dsimp only
    rw [sub_div, mul_div_assoc]

variable {i j l : ι} {p q r u v : ℝ} {a b d : ι → ℝ}

/-- The weighted sum of i and j starts below feature l and ends above it,
even after perturbing the signals by the allowed factor k. -/
def Rise (k : ℝ) (a b : ι → ℝ) (i j l : ι) (p q : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ k * (p * a i + q * a j) < a l ∧ k * b l < p * b i + q * b j

private theorem signs {x y : ι → ℝ} (h : Rise k a b i j l p q)
    (hx : Scaled k a x) (hy : Scaled k b y) :
    p * x i + q * x j < x l ∧ y l < p * y i + q * y j := by
  obtain ⟨hp, hq, low, high⟩ := h
  obtain ⟨v, hv, old⟩ := hx
  obtain ⟨w, hw, new⟩ := hy
  constructor
  · linarith only [mul_lt_mul_of_pos_left low hv, (old l).1,
      mul_le_mul_of_nonneg_left (old i).2 hp, mul_le_mul_of_nonneg_left (old j).2 hq]
  · linarith only [mul_lt_mul_of_pos_left high hw, (new l).2,
      mul_le_mul_of_nonneg_left (new i).1 hp, mul_le_mul_of_nonneg_left (new j).1 hq]

theorem Rise.increase (h : Rise k a b i j l p q) (add : Added k a b d) :
    d l < p * d i + q * d j := by
  obtain ⟨x, y, t, hx, hy, ht, eq⟩ := add
  obtain ⟨low, high⟩ := signs h hx hy
  rw [eq l, eq i, eq j]
  linarith only [high, mul_le_mul_of_nonneg_left low.le ht]

theorem Rise.decrease (h : Rise k b a i j l p q) (add : Added k a b d) :
    p * d i + q * d j < d l := by
  obtain ⟨x, y, t, hx, hy, ht, eq⟩ := add
  obtain ⟨low, high⟩ := signs h hy hx
  rw [eq l, eq i, eq j]
  linarith only [low, mul_le_mul_of_nonneg_left high.le ht]

/-- A fall in PE and a rise in PG limit the relative gain of i.
The auxiliary feature j makes the PE test stronger when it receives
a nonnegative amount of the incoming composition. -/
theorem gain_limit (fit : Reduced n k α m) (hs : s ≤ t) (ht : t ≤ n)
    (pe : Rise k (m t).pe (m s).pe i j l p r)
    (pg : Rise k (m s).pg (m t).pg i j l q 0) : p * α i < q * α l := by
  obtain ⟨d, pos, a, b⟩ := additions fit hs ht
  have fall := pe.decrease a
  have rise := pg.increase b
  have extra := mul_nonneg pe.2.1 (mul_nonneg (fit.2.1 j).le (pos j))
  by_contra! h
  linarith only [fall, extra, mul_lt_mul_of_pos_left rise (fit.2.1 l),
    mul_le_mul_of_nonneg_right h (pos i)]

/-- A second pair of contrasts can contradict both gain limits at once. -/
theorem obstruction (fit : Reduced n k α m) (hs : s ≤ t) (ht : t ≤ n)
    (pe : Rise k (m s).pe (m t).pe i j l p q)
    (pg : Rise k (m t).pg (m s).pg i j l u v)
    (first : p * α i ≤ u * α l) (second : q * α j ≤ v * α l) : False := by
  obtain ⟨d, pos, a, b⟩ := additions fit hs ht
  linarith only [pe.increase a, mul_lt_mul_of_pos_left (pg.decrease b) (fit.2.1 l),
    mul_le_mul_of_nonneg_right first (pos i), mul_le_mul_of_nonneg_right second (pos j)]

/-- Allow an auxiliary term in each class. Both auxiliary terms are
nonnegative on the added amounts and so can be dropped. -/
theorem gain_bound {h : ι} (fit : Reduced n k α m) (hs : s ≤ t) (ht : t ≤ n)
    (pe : Rise k (m t).pe (m s).pe i j l p r)
    (pg : Rise k (m t).pg (m s).pg l h i q v) : p * q * α i < α l := by
  obtain ⟨d, pos, a, b⟩ := additions fit hs ht
  have fall := pe.decrease a
  have extra := mul_nonneg pe.2.1 (mul_nonneg (fit.2.1 j).le (pos j))
  have low : q * d l ≤ d i :=
    (le_add_of_nonneg_right (mul_nonneg pg.2.1 (pos h))).trans (pg.decrease b).le
  by_contra! bad
  linarith only [fall, extra, mul_le_mul_of_nonneg_left low (mul_nonneg pe.1 (fit.2.1 i).le),
    mul_le_mul_of_nonneg_right bad (pos l)]

/-- The same contradiction when PE falls and PG rises. -/
theorem obstruction_pg (fit : Reduced n k α m) (hs : s ≤ t) (ht : t ≤ n)
    (pe : Rise k (m t).pe (m s).pe i j l p q)
    (pg : Rise k (m s).pg (m t).pg i j l u v)
    (first : u * α l ≤ p * α i) (second : v * α l ≤ q * α j) : False := by
  obtain ⟨d, pos, a, b⟩ := additions fit hs ht
  linarith only [pe.decrease a, mul_lt_mul_of_pos_left (pg.increase b) (fit.2.1 l),
    mul_le_mul_of_nonneg_right first (pos i), mul_le_mul_of_nonneg_right second (pos j)]

/-! ## The cis-vaccenate data

After omitting 14:0/17:1, the reference 16:0/16:0 has index 2.
The two terms are 14:0/18:1 and 18:1/16:1, now at indices 1 and 6.
The second comparison in A uses 14:0/16:1 at index 0 as well.
-/

/-- In A, compare minute 5 with 41 and with 30. The two gain bounds
conflict with the change in B from minute 3 to 4. -/
theorem cis {α : Fin 9 → ℝ}
    (a : Reduced 6 (factor 0.04791) α (pullback Contrast.omit cisA))
    (b : Reduced 6 (factor 0.04791) α (pullback Contrast.omit cisB)) : False := by
  have first : 1.13 * α 1 < 7.6 * α 2 := by
    apply gain_limit a (s := 1) (t := 6) (j := 0) (r := 0) (by decide) (by decide) <;>
      norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        cisA, cisAInts, Integers.read, factor]
  have second : 0.02808 * α 6 < 0.2583 * α 2 := by
    apply gain_limit a (s := 1) (t := 5) (j := 0) (r := 0.20886) (by decide) (by decide) <;>
      norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        cisA, cisAInts, Integers.read, factor]
  apply obstruction b (s := 0) (t := 1) (i := 1) (j := 6) (l := 2)
    (p := 1.158435) (q := 0.0080507) (u := 8.56581) (v := 0.074071) (by decide) (by decide)
  · norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        cisB, cisBInts, Integers.read, factor]
  · norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        cisB, cisBInts, Integers.read, factor]
  · linarith only [first, a.2.1 2]
  · linarith only [second, a.2.1 2]

/-- Requiring all ten features to fit cannot repair the contradiction. -/
theorem cis_full {α : Fin 10 → ℝ}
    (a : Reduced 6 (factor 0.04791) α cisA) (b : Reduced 6 (factor 0.04791) α cisB) : False :=
  cis (restrict Contrast.omit a) (restrict Contrast.omit b)

/-! ## Other sheets after omitting 14:0/17:1

The gains in each bound are indexed in the remaining nine channels.
Only the inequalities on the listed rows enter the comparisons.
-/

/-- In palmitate A, later comparisons from minutes 2 to 20 and 10 to 15
conflict with the first interval, minutes 1 to 2. -/
theorem palm {α : Fin 9 → ℝ}
    (a : Reduced 5 (factor 0.029) α (pullback Contrast.omit palmA)) : False := by
  have first : 2.78 * 0.14 * α 1 < α 8 := by
    apply gain_bound a (s := 1) (t := 5) (j := 0) (h := 0) (r := 0) (v := 0)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        palmA, palmAInts, Integers.read, factor]
  have second : 0.2379 * 1.304 * α 2 < α 8 := by
    apply gain_bound a (s := 3) (t := 4) (j := 1) (h := 0) (r := 2.23217) (v := 0)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        palmA, palmAInts, Integers.read, factor]
  apply obstruction a (s := 0) (t := 1) (i := 1) (j := 2) (l := 8)
    (p := 2.7237) (q := 0.0368) (u := 8.1948) (v := 0.119) (by decide) (by decide)
  · norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        palmA, palmAInts, Integers.read, factor]
  · norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        palmA, palmAInts, Integers.read, factor]
  · linarith only [first, a.2.1 8]
  · linarith only [second, a.2.1 8]

/-- On the palmitoylate sheet, use minutes 12 to 31 in A and 1 to 3
in B to bound the gains. Test those bounds on minutes 3 to 50 in A. -/
theorem ole {α : Fin 9 → ℝ}
    (a : Reduced 6 (factor 0.0335) α (pullback Contrast.omit oleA))
    (b : Reduced 4 (factor 0.0335) α (pullback Contrast.omit oleB)) : False := by
  have first : 0.09 * 3.1 * α 4 < α 1 := by
    apply gain_bound a (s := 3) (t := 5) (j := 0) (h := 0) (r := 0.01) (v := 0.4)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        oleA, oleAInts, Integers.read, factor]
  have second : 0.055791 * 10.602 * α 4 < α 7 := by
    apply gain_bound b (s := 0) (t := 1) (j := 0) (h := 0) (r := 0) (v := 0)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        oleB, oleBInts, Integers.read, factor]
  apply obstruction_pg a (s := 1) (t := 6) (i := 1) (j := 7) (l := 4)
    (p := 5.1656) (q := 5.7584) (u := 0.9595) (v := 3.4059) (by decide) (by decide)
  · norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        oleA, oleAInts, Integers.read, factor]
  · norm_num [Rise, pullback, Contrast.omit, Fin.succAbove,
        oleA, oleAInts, Integers.read, factor]
  · linarith only [first, a.2.1 4]
  · linarith only [second, a.2.1 4]

/-! ## The five-feature subset

Here all indices refer to the order in five. The three tests below
therefore use none of the labels containing 14:0 or 17:1.
-/

/-- In cis-vaccenate A use minutes 5 to 9, and in B use minutes 18
to 30. The decisive comparison in B goes from minute 3 to 4. -/
theorem cis_five {α : Fin 5 → ℝ}
    (a : Reduced 6 (factor 0.018) α (pullback five cisA))
    (b : Reduced 6 (factor 0.018) α (pullback five cisB)) : False := by
  have first : 0.11708 * 2.2589 * α 3 < α 0 := by
    apply gain_bound a (s := 1) (t := 2) (j := 1) (h := 0) (r := 0.007767) (v := 0)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, five, cisA, cisAInts, Integers.read, factor]
  have second : 1.293 * 0.484 * α 3 < α 4 := by
    apply gain_bound b (s := 4) (t := 5) (j := 0) (h := 0) (r := 0) (v := 0.1274)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, five, cisB, cisBInts, Integers.read, factor]
  apply obstruction_pg b (s := 0) (t := 1) (i := 0) (j := 4) (l := 3)
    (p := 2.318) (q := 0.613) (u := 0.612) (v := 0.382) (by decide) (by decide)
  · norm_num [Rise, pullback, five, cisB, cisBInts, Integers.read, factor]
  · norm_num [Rise, pullback, five, cisB, cisBInts, Integers.read, factor]
  · linarith only [first, a.2.1 3]
  · linarith only [second, a.2.1 3]

/-- In palmitate, compare minutes 1 to 2 in A and 5 to 10 in B.
The resulting limits conflict with minutes 2 to 15 in A. -/
theorem palm_five {α : Fin 5 → ℝ}
    (a : Reduced 5 (factor 0.0105) α (pullback five palmA))
    (b : Reduced 5 (factor 0.0105) α (pullback five palmB)) : False := by
  have first : 3.8 * 0.1863 * α 4 < α 1 := by
    apply gain_bound a (s := 0) (t := 1) (j := 0) (h := 3) (r := 0) (v := 0.35315)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, five, palmA, palmAInts, Integers.read, factor]
  have second : 1.2318 * 0.832 * α 4 < α 3 := by
    apply gain_bound b (s := 2) (t := 3) (j := 0) (h := 0) (r := 0) (v := 0)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, five, palmB, palmBInts, Integers.read, factor]
  apply obstruction_pg a (s := 1) (t := 4) (i := 1) (j := 3) (l := 4)
    (p := 0.0325) (q := 0.6852) (u := 0.0225) (v := 0.7015) (by decide) (by decide)
  · norm_num [Rise, pullback, five, palmA, palmAInts, Integers.read, factor]
  · norm_num [Rise, pullback, five, palmA, palmAInts, Integers.read, factor]
  · linarith only [first, a.2.1 4]
  · linarith only [second, a.2.1 4]

/-- On the palmitoylate sheet the three intervals in A alone suffice.
Compare minutes 3 to 7, 31 to 50, and 7 to 20. -/
theorem ole_five {α : Fin 5 → ℝ}
    (a : Reduced 6 (factor 0.017) α (pullback five oleA)) : False := by
  have first : 0.2075 * 2.64 * α 1 < α 0 := by
    apply gain_bound a (s := 1) (t := 2) (j := 0) (h := 0) (r := 0) (v := 0)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, five, oleA, oleAInts, Integers.read, factor]
  have second : 0.555 * 1.17 * α 1 < α 3 := by
    apply gain_bound a (s := 5) (t := 6) (j := 0) (h := 0) (r := 0) (v := 0)
      (by decide) (by decide) <;>
      norm_num [Rise, pullback, five, oleA, oleAInts, Integers.read, factor]
  apply obstruction_pg a (s := 2) (t := 4) (i := 0) (j := 3) (l := 1)
    (p := 2.27) (q := 1.18) (u := 1.24) (v := 0.76) (by decide) (by decide)
  · norm_num [Rise, pullback, five, oleA, oleAInts, Integers.read, factor]
  · norm_num [Rise, pullback, five, oleA, oleAInts, Integers.read, factor]
  · linarith only [first, a.2.1 1]
  · linarith only [second, a.2.1 1]

end
end LipidPanel.Contrast
