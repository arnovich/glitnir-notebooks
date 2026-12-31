import Mathlib.Tactic.FieldSimp
import LipidPanel.Cross

/-! # A reusable rejection test

This file proves the inequalities behind the optional arithmetic
screen. Each edge of a path through samples uses one observed feature.
A successful pair of comparisons gives an edge between features,
bounding the ratio of two response factors. A cycle whose product
exceeds one rules out a fit. The converse is not asserted.
-/

namespace LipidPanel.Screen
noncomputable section

open Dual

variable {ι : Type*} {k G H p q : ℝ} {a b : ι → ℝ} {s t u n : ℕ} {i j l : ι}

/-- A lower bound on the growth of a corrected row scale.
Choose one feature per jump and multiply along increasing times. -/
inductive Growth (k : ℝ) (x : ℕ → ι → ℝ) : ℕ → ℕ → ℝ → Prop where
  | jump {s t : ℕ} (st : s < t) (i : ι) :
      Growth k x s t (x s i / (k * x t i))
  | join {s u t : ℕ} {g h : ℝ} (first : Growth k x s u g) (last : Growth k x u t h) :
      Growth k x s t (g * h)

variable {x : ℕ → ι → ℝ}

theorem Growth.lt (g : Growth k x s t G) : s < t := by
  induction g with
  | jump st _ => exact st
  | join _ _ first last => exact first.trans last

theorem Growth.bound (g : Growth k x s t G) {v : ℕ → ℝ} (hk : 0 < k)
    (hx : ∀ r ≤ n, ∀ h, 0 < x r h)
    (step : ∀ r m, r < m → m ≤ n → ∀ h, v r * x r h ≤ k * (v m * x m h))
    (ht : t ≤ n) : 0 < G ∧ G * v s ≤ v t := by
  induction g with
  | @jump r m rm i =>
    have pos := mul_pos hk (hx m ht i)
    refine ⟨div_pos (hx r (rm.le.trans ht) i) pos, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    linarith only [step r m rm ht i]
  | @join r m w z y _ last ih ih' =>
    obtain ⟨hp, h⟩ := ih (last.lt.le.trans ht)
    obtain ⟨hp', h'⟩ := ih' ht
    refine ⟨mul_pos hp hp', ?_⟩
    rw [mul_comm z y, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hp'.le).trans h'

/-- The cheaper of two endpoint bounds. A vanishing second denominator
imposes no further restriction when the numerator is positive. -/
def ratio (k G : ℝ) (a b : ι → ℝ) (i j : ι) : ℝ :=
  if G * b i ≤ k * a i then 0
  else if 0 < k * G * b j - a j then
    min (b i / (k * b j)) ((G * b i - k * a i) / (k * G * b j - a j))
  else b i / (k * b j)

private theorem rate_or_zero (hk : 0 < k) (hb : ∀ i, 0 < b i) :
    ratio k G a b i j = 0 ∨ Rate k a b i j G (ratio k G a b i j) := by
  unfold ratio
  split
  · exact Or.inl rfl
  next h =>
    have hpos := lt_of_not_ge h
    have top := sub_pos.mpr hpos
    have den := mul_pos hk (hb j)
    have first := div_pos (hb i) den
    right
    split
    next hd =>
      refine ⟨le_min first.le (div_pos top hd).le, hpos,
        (le_div_iff₀ den).mp (min_le_left _ _), (le_div_iff₀ hd).mp (min_le_right _ _)⟩
    next hd =>
      exact ⟨first.le, hpos, (div_mul_cancel₀ _ den.ne').le,
        (mul_nonpos_of_nonneg_of_nonpos first.le (le_of_not_gt hd)).trans top.le⟩

/-- An edge directed from j to i means αᵢ ≥ r αⱼ. -/
def Edge (α : ι → ℝ) (j i : ι) (r : ℝ) : Prop :=
  0 ≤ r ∧ r * α j ≤ α i

variable {α : ι → ℝ} {m : ℕ → Row ι}

theorem Edge.join (first : Edge α l j p) (last : Edge α j i q) :
    Edge α l i (p * q) := by
  refine ⟨mul_nonneg first.1 last.1, ?_⟩
  rw [mul_comm p q, mul_assoc]
  exact (mul_le_mul_of_nonneg_left first.2 last.1).trans last.2

theorem Edge.cycle (edge : Edge α i i p) (ha : 0 < α i) : p ≤ 1 :=
  (mul_le_mul_iff_left₀ ha).mp (by simpa only [one_mul] using edge.2)

/-- Any two paths through the same gap give a valid multiplier.
Taking a maximum over a finite set simply chooses one of these paths.
The proof also covers complete replacement in the gap. -/
theorem edge (fit : Reduced n k α m) (hm : ∀ r ≤ n, Positive (m r))
    (ht : t ≤ n) (ga : Growth k (fun r => (m r).pe) s t G)
    (gb : Growth k (fun r => (m r).pg) s t H) (i j : ι) :
    Edge α j i (ratio k G (m s).pe (m t).pe i j *
      ratio k H (m s).pg (m t).pg j i) := by
  have hk := zero_lt_one.trans_le fit.1
  have ha := fit.2.1
  rcases rate_or_zero (i := i) (j := j) (G := G) (a := (m s).pe)
      hk (fun l => (hm t ht l).1) with zero | pe
  · rw [zero, zero_mul]
    exact ⟨le_rfl, (zero_mul _).le.trans (ha i).le⟩
  rcases rate_or_zero (i := j) (j := i) (G := H) (a := (m s).pg)
      hk (fun l => (hm t ht l).2) with zero | pg
  · rw [zero, mul_zero]
    exact ⟨le_rfl, (zero_mul _).le.trans (ha i).le⟩
  obtain ⟨V, W, prefix', _⟩ := prefixes fit
  obtain ⟨vt, _, pos, step⟩ := prefix' t ht
  have v := ga.bound (n := t) (v := V t) hk
    (fun r hr l => (hm r (hr.trans ht) l).1)
    (fun r u h h' => (step r u h h').pe) le_rfl
  have w := gb.bound (n := t) (v := W t) hk
    (fun r hr l => (hm r (hr.trans ht) l).2)
    (fun r u h h' => (step r u h h').pg) le_rfl
  obtain ⟨vs, ws⟩ := pos s ga.lt.le
  exact ⟨mul_nonneg pe.1 pg.1, (step s t ga.lt le_rfl).rate ha
    (hm t ht i).1 vs ws vt v.2 w.2 pe pg⟩

end
end LipidPanel.Screen
