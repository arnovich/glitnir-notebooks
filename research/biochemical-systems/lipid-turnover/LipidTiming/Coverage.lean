import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import LipidTiming.Limits
import LipidTiming.Necessary
import LipidTiming.Positive

/-! # Retention and coverage in palmitate A

The source is nonnegative, so each measured coordinate keeps at least
its retained contribution. Following different features through a chain
of gaps bounds the change in the unknown sample scale. Closing the chain
with each feature in turn bounds the retained part of the initial
measured mass. No comparison of the two clocks is needed.
-/

namespace LipidTiming.Palm
noncomputable section

variable {ι : Type*}

private structure Reading (k v : ℝ) (b m x : ι → ℝ) : Prop where
  scale : 0 < v
  signal : ∀ i, 0 < m i
  amount : ∀ i, 0 < x i
  bounds : ∀ i, v * m i ≤ b i * x i ∧ b i * x i ≤ k * (v * m i)

variable {v w u k R S p q : ℝ} {a b m x y : ι → ℝ}

private theorem Reading.gain (h : Reading k v b m x) (i : ι) : 0 < b i :=
  pos_of_mul_pos_left ((mul_pos h.scale (h.signal i)).trans_le (h.bounds i).1) (h.amount i).le

private theorem Reading.factor_pos (h : Reading k v b m x) (i : ι) : 0 < k :=
  pos_of_mul_pos_left ((mul_pos (h.gain i) (h.amount i)).trans_le (h.bounds i).2)
    (mul_pos h.scale (h.signal i)).le

/-- A retained weight R relates two row scales v,w with cost p. -/
private structure Link (v w R p : ℝ) : Prop where
  weight : 0 < R
  cost : 0 < p
  bound : R * v ≤ p * w

private theorem Link.join (f : Link v w R p) (g : Link w u S q) :
    Link v u (R*S) (p*q) := by
  refine ⟨mul_pos f.weight g.weight, mul_pos f.cost g.cost, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left f.bound g.weight.le,
    mul_le_mul_of_nonneg_left g.bound f.cost.le]

/-- Every gap, including one with no new inflow, retains at least
the old contribution in each coordinate. -/
private theorem retained [Fintype ι] {r : ℝ} {P Q : Row ι} (g : Gap r P Q) :
    0 < r ∧ (∀ i, r * P.pe i ≤ Q.pe i) ∧ (∀ i, r * P.pg i ≤ Q.pg i) := by
  refine ⟨g.pe.bounds.1, fun i => ?_, fun i => ?_⟩
  · rw [← sub_nonneg, ← g.first.incoming i (g.continuous i)]
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      mul_nonneg (g.pe.rising t ht) ((g.source t ht).1 i)
  · rw [← sub_nonneg, ← g.second.incoming i (g.continuous i)]
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      mul_nonneg (g.pg.rising t ht) ((g.source t ht).1 i)

private theorem jump (s : Reading k v b a x) (t : Reading k w b m y)
    (hr : 0 < R) (keep : ∀ i, R * x i ≤ y i) (j : ι) :
    Link v w R (k * (m j / a j)) := by
  refine ⟨hr, mul_pos (s.factor_pos j) (div_pos (t.signal j) (s.signal j)), ?_⟩
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (s.signal j)]
  linarith only [mul_le_mul_of_nonneg_left (s.bounds j).1 hr.le,
    mul_le_mul_of_nonneg_left (keep j) (s.gain j).le, (t.bounds j).2]

private theorem two_step {x y z : ι → ℝ} (s : Reading k v b a x) (t : Reading k w b m z)
    (hr : 0 < R) (hs : 0 < S) (first : ∀ i, R * x i ≤ y i) (last : ∀ i, S * y i ≤ z i)
    (j : ι) : Link v w (R*S) (k * (m j / a j)) := by
  apply jump s t (mul_pos hr hs) _ j
  intro i
  rw [mul_comm R, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (first i) hs.le).trans (last i)

/-- Four comparisons of row scales cost four factors of k. Comparing
the two endpoints on each measured coordinate costs one more. -/
private theorem coverage [Fintype ι] [Nonempty ι] {p₁ p₂ p₃ p₄ c : ℝ}
    (s : Reading k v b a x) (t : Reading k w b m y) (total : (∑ i, y i) ≤ 1)
    (link : Link v w R (k*p₁ * (k*p₂) * (k*p₃) * (k*p₄))) (hc : 0 < c)
    (contrast : ∀ i, p₁*p₂*p₃*p₄ * a i ≤ c * m i) :
    R * (∑ i, x i) ≤ c * k^5 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hk := s.factor_pos j
  have pos := mul_pos hc (pow_pos hk 5)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left total pos.le).trans (mul_one _).le)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (mul_le_mul_iff_right₀ (s.gain i)).mp
  calc
    b i * (R * x i) = R * (b i * x i) := mul_left_comm _ _ _
    _ ≤ R * (k * (v * a i)) := mul_le_mul_of_nonneg_left (s.bounds i).2 link.weight.le
    _ = k * a i * (R * v) := by ring
    _ ≤ k * a i * (k*p₁ * (k*p₂) * (k*p₃) * (k*p₄) * w) :=
      mul_le_mul_of_nonneg_left link.bound (mul_pos hk (s.signal i)).le
    _ = p₁*p₂*p₃*p₄ * a i * (k^5 * w) := by ring
    _ ≤ c * m i * (k^5 * w) :=
      mul_le_mul_of_nonneg_right (contrast i) (mul_pos (pow_pos hk 5) t.scale).le
    _ = c * k^5 * (w * m i) := by ring
    _ ≤ c * k^5 * (b i * y i) := mul_le_mul_of_nonneg_left (t.bounds i).1 pos.le
    _ = b i * (c * k^5 * y i) := (mul_left_comm _ _ _).symm

variable {r : ℕ → ℝ}

private def pg (t : ℕ) := (palmA t).pg

private theorem pg_contrast (i : Fin 10) :
    pg 1 2 / pg 0 2 * (pg 2 1 / pg 1 1) * (pg 4 8 / pg 2 8) * (pg 5 1 / pg 4 1) *
      pg 0 i ≤ 0.263 * pg 5 i := by
  norm_num [pg, palmA, palmAInts, Integers.read]
  fin_cases i <;> norm_num

/-- The product of the five retained weights times the initial PG
coverage is at most 0.263 for exact readings. -/
theorem pg_coverage {X : ℕ → Row (Fin 10)} {a b : Fin 10 → ℝ}
    (hx : ∀ t ≤ 5, Composition (X t) ∧ Seen k a b (palmA t) (X t))
    (G : ∀ t < 5, Nonempty (Gap (r t) (X t) (X (t+1)))) :
    r 0 * r 1 * r 2 * r 3 * r 4 * (∑ i, (X 0).pg i) ≤ 0.263 * k^5 := by
  have reading (t : ℕ) (ht : t ≤ 5) : ∃ w, Reading k w b (pg t) (X t).pg := by
    obtain ⟨comp, _, w, _, hw, obs⟩ := hx t ht
    exact ⟨w, hw, fun i => (palmA_pos t ht i).2, fun i => (comp.1 i).2, fun i => (obs i).2⟩
  choose! w read using reading
  have keep (t : ℕ) (ht : t < 5) := retained (G t ht).some
  have g (t : ℕ) (ht : t < 5) := jump (read t ht.le) (read (t+1) ht)
    (keep t ht).1 (keep t ht).2.2
  have h := two_step (read 2 (by decide)) (read 4 (by decide))
    (keep 2 (by decide)).1 (keep 3 (by decide)).1
    (keep 2 (by decide)).2.2 (keep 3 (by decide)).2.2 8
  have chain := (((g 0 (by decide) 2).join (g 1 (by decide) 1)).join h).join (g 4 (by decide) 1)
  rw [← mul_assoc (r 0 * r 1) (r 2) (r 3)] at chain
  exact coverage (read 0 (by decide)) (read 5 le_rfl) (hx 5 le_rfl).1.2.2 chain
    (by norm_num) pg_contrast

private def pe (t : ℕ) := (pullback dropOne palmA t).pe

private theorem pe_contrast (i : Fin 9) :
    pe 1 8 / pe 0 8 * (pe 2 1 / pe 1 1) * (pe 3 6 / pe 2 6) * (pe 5 1 / pe 3 1) *
      pe 0 i ≤ 0.760 * pe 5 i := by
  norm_num [pe, pullback, dropOne, Fin.succAbove, palmA, palmAInts, Integers.read]
  fin_cases i <;> norm_num

/-- Without 14:0/17:1 the analogous PE comparison uses only the nine
retained labels, including in the initial measured mass. -/
theorem pe_nine_coverage {X : ℕ → Row (Fin 9)} {a b : Fin 9 → ℝ}
    (hx : ∀ t ≤ 5, Composition (X t) ∧ Seen k a b (pullback dropOne palmA t) (X t))
    (G : ∀ t < 5, Nonempty (Gap (r t) (X t) (X (t+1)))) :
    r 0 * r 1 * r 2 * r 3 * r 4 * (∑ i, (X 0).pe i) ≤ 0.760 * k^5 := by
  have reading (t : ℕ) (ht : t ≤ 5) : ∃ v, Reading k v a (pe t) (X t).pe := by
    obtain ⟨comp, v, _, hv, _, obs⟩ := hx t ht
    exact ⟨v, hv, fun i => (palmA_pos t ht (dropOne i)).1, fun i => (comp.1 i).1,
      fun i => (obs i).1⟩
  choose! v read using reading
  have keep (t : ℕ) (ht : t < 5) := retained (G t ht).some
  have g (t : ℕ) (ht : t < 5) := jump (read t ht.le) (read (t+1) ht)
    (keep t ht).1 (keep t ht).2.1
  have h := two_step (read 3 (by decide)) (read 5 le_rfl)
    (keep 3 (by decide)).1 (keep 4 (by decide)).1
    (keep 3 (by decide)).2.1 (keep 4 (by decide)).2.1 1
  have chain := (((g 0 (by decide) 8).join (g 1 (by decide) 1)).join (g 2 (by decide) 6)).join h
  rw [← mul_assoc (r 0 * r 1 * r 2) (r 3) (r 4)] at chain
  exact coverage (read 0 (by decide)) (read 5 le_rfl) (hx 5 le_rfl).1.2.1 chain
    (by norm_num) pe_contrast

end
end LipidTiming.Palm
