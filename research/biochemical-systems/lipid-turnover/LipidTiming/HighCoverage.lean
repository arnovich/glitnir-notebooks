import Mathlib.Algebra.BigOperators.Field
import LipidTiming.Aggregate
import LipidTiming.History

/-! # Exact fits with high measured coverage

Use unit response in both classes and common retention 0.4 throughout.
Every measured panel covers 95 percent of its class at the sample
times, with an optional higher initial PG share to match an aggregate
reading. These are assumptions for a mathematical example.
-/

namespace LipidTiming.HighCoverage
noncomputable section

open Filter

/-- A history with prescribed sample coverage. D bounds the two timing
densities relative to one another and the variation of each source
coordinate within a gap. -/
def Fit (n : ℕ) (D : ℝ) (m X : ℕ → Row (Fin 10)) (initialPG : ℝ := 0.95) : Prop :=
  (∀ t ≤ n, Interior (X t) ∧ Seen 1 (fun _ => 1) (fun _ => 1) (m t) (X t) ∧
    (∑ i, (X t).pe i) = 0.95 ∧
    (∑ i, (X t).pg i) = (if t = 0 then initialPG else 0.95)) ∧
  ∀ t < n, ∃ g : Gap 0.4 (X t) (X (t+1)), g.Active ∧ g.Skew D ∧ g.Range D

/-- In units of one twentieth, the initial coverage is at most 20.
All subsequent rows have coverage 19 in the same units. -/
private def cap (t : ℕ) : ℕ := if t = 0 then 20 else 19

/-- Cross-multiply to check that each new share exceeds 2/5 of its
predecessor. The new row has coverage 19/20, giving 5·19 = 95. -/
private def jump (t : ℕ) (x y : Fin 10 → ℕ) : Prop :=
  ∀ i, 2 * cap t * x i * (∑ j, y j) < 95 * y i * (∑ j, x j)

private def checks (n : ℕ) (m : ℕ → Integers) : Prop :=
  ∀ t : Fin n, jump t (m t).pe (m (t.val+1)).pe ∧ jump t (m t).pg (m (t.val+1)).pg

private theorem tested :
    checks 5 palmAInts ∧ checks 5 palmBInts ∧ checks 6 oleAInts ∧ checks 4 oleBInts ∧
    checks 6 cisAInts ∧ checks 6 cisBInts := by
  unfold checks jump
  decide +kernel

private def share (s : ℝ) (x : Fin 10 → ℝ) (i : Fin 10) : ℝ :=
  s / (∑ j, x j) * x i

private def profile (m : ℕ → Row (Fin 10)) (s : ℝ) (t : ℕ) : Row (Fin 10) :=
  ⟨share 0.95 (m t).pe, share (if t = 0 then s else 0.95) (m t).pg⟩

private theorem total_pos {x : Fin 10 → ℝ} (hx : ∀ i, 0 < x i) : 0 < ∑ i, x i :=
  Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty

private theorem normalized {s : ℝ} {x : Fin 10 → ℝ}
    (hs : 0 < s) (hs' : s < 1) (hx : ∀ i, 0 < x i) :
    Inside (share s x) ∧ (∑ i, share s x i) = s ∧ 0 < s / ∑ i, x i := by
  have pos := total_pos hx
  have eq : (∑ i, share s x i) = s := by
    unfold share
    rw [← Finset.mul_sum, div_mul_cancel₀ _ pos.ne']
  exact ⟨⟨fun i => mul_pos (div_pos hs pos) (hx i), eq.trans_lt hs'⟩,
    eq, div_pos hs pos⟩

private theorem exceeds {x y : Fin 10 → ℕ} {t : ℕ} {s : ℝ}
    (hs : s < 1) (hx : ∀ i, 0 < (x i : ℝ)) (hy : ∀ i, 0 < (y i : ℝ))
    (h : jump t x y) (i : Fin 10) :
    0.4 * share (if t = 0 then s else 0.95) (fun j => (x j : ℝ)) i <
      share 0.95 (fun j => (y j : ℝ)) i := by
  have limit : 20 * (if t = 0 then s else 0.95) ≤ (cap t : ℝ) := by
    by_cases ht : t = 0
    · norm_num [cap, ht]
      linarith
    · norm_num [cap, ht]
  have lt := (Nat.cast_lt (α := ℝ)).mpr (h i)
  push_cast at lt
  have bound := mul_le_mul_of_nonneg_right limit
    (mul_pos (hx i) (total_pos hy)).le
  unfold share
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc,
      div_lt_div_iff₀ (total_pos hx) (total_pos hy)]
  linarith only [bound, lt]

private def addition (x y : Fin 10 → ℝ) (i : Fin 10) : ℝ :=
  (y i - 0.4 * x i) / 0.6

private theorem addition_inside {x y : Fin 10 → ℝ}
    (hx : 0.95 ≤ ∑ i, x i) (hy : (∑ i, y i) = 0.95)
    (step : ∀ i, 0.4 * x i < y i) : Inside (addition x y) := by
  refine ⟨fun i => div_pos (sub_pos.mpr (step i)) (by norm_num), ?_⟩
  unfold addition
  rw [← Finset.sum_div, div_lt_one (by norm_num : (0 : ℝ) < 0.6),
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith only [hx, hy]

private theorem replace (x y : Fin 10 → ℝ) (i : Fin 10) :
    y i = 0.4 * x i + (1 - 0.4) * addition x y i := by
  unfold addition
  ring

/-- Only the measured totals and the strict inequalities on successive
observations are needed to obtain interior incoming compositions. -/
private theorem run {n : ℕ} {m : ℕ → Integers} {s : ℝ}
    (hm : ∀ t ≤ n, Positive (m t).read) (test : checks n m) (hs : 0.95 ≤ s) (hs' : s < 1) :
    ∀ᶠ D : ℝ in atTop,
      Fit n D (fun t => (m t).read) (profile (fun t => (m t).read) s) s := by
  let X := profile (fun t => (m t).read) s
  have interval (t : ℕ) : 0.95 ≤ (if t = 0 then s else 0.95) ∧
      (if t = 0 then s else 0.95) < 1 := by
    split
    · exact ⟨hs, hs'⟩
    · norm_num
  have obs (t : ℕ) (ht : t ≤ n) :
      Interior (X t) ∧ Seen 1 (fun _ => 1) (fun _ => 1) (m t).read (X t) ∧
      (∑ i, (X t).pe i) = 0.95 ∧ (∑ i, (X t).pg i) = (if t = 0 then s else 0.95) := by
    obtain ⟨low, high⟩ := interval t
    obtain ⟨p, ep, vp⟩ := normalized (s := 0.95) (by norm_num) (by norm_num)
      (fun i => (hm t ht i).1)
    obtain ⟨q, eq, vq⟩ := normalized ((by norm_num : (0 : ℝ) < 0.95).trans_le low) high
      (fun i => (hm t ht i).2)
    exact ⟨⟨p, q⟩, ⟨_, _, vp, vq, fun i => by simp [X, profile, share]⟩, ep, eq⟩
  let z (t : ℕ) : Row (Fin 10) :=
    ⟨addition (X t).pe (X (t+1)).pe, addition (X t).pg (X (t+1)).pg⟩
  have interior (t : ℕ) (ht : t < n) : Interior (z t) := by
    obtain ⟨px, qx⟩ := (obs t ht.le).2.2
    obtain ⟨py, qy⟩ := (obs (t+1) ht).2.2
    rw [ite_eq_right (Nat.succ_ne_zero t)] at qy
    have step := test ⟨t, ht⟩
    refine ⟨addition_inside px.ge py ?_, addition_inside ?_ qy ?_⟩
    · simpa only [X, profile, Integers.read, ite_self] using
        exceeds (s := 0.95) (by norm_num) (fun i => (hm t ht.le i).1)
          (fun i => (hm (t+1) ht i).1) step.1
    · rw [qx]
      exact (interval t).1
    · simpa only [X, profile, Integers.read, ite_eq_right (Nat.succ_ne_zero t)] using
        exceeds hs' (fun i => (hm t ht.le i).2) (fun i => (hm (t+1) ht i).2) step.2
  have E : ∀ᶠ D : ℝ in atTop, ∀ j : Fin n, Matched (trade D D) (z j.val) :=
    eventually_all.mpr fun j => eventually_matched (interior j.val j.isLt)
  filter_upwards [eventually_gt_atTop (1 : ℝ), E] with D hd match'
  exact ⟨obs, fun t ht => realize (by norm_num) (obs t ht.le).1 hd hd (match' ⟨t, ht⟩)
    (fun i => ⟨replace (X t).pe (X (t+1)).pe i, replace (X t).pg (X (t+1)).pg i⟩)⟩

/-- With unit response for the unmeasured coordinate as well, the
minute-one aggregate fixes the initial PG share. -/
private theorem aggregate :
    Palm.Aggregate 1 1 (fun _ => 1)
      (profile palmA (Palm.measuredPG / Palm.aggregatePG) 0).pg := by
  have eq : Palm.measuredPG / Palm.aggregatePG / (∑ i, (palmA 0).pg i) =
      1 / Palm.aggregatePG := by
    rw [Palm.measured_sum]
    norm_num [Palm.measuredPG, Palm.aggregatePG]
  refine ⟨1 / Palm.aggregatePG, 1, by norm_num [Palm.aggregatePG], one_pos,
    fun i => ?_, ?_, ?_, ?_⟩
  · simp [profile, share, eq]
  all_goals
    simp only [one_mul, add_sub_cancel, Palm.aggregatePG]
    norm_num

/-- All six tables have exact unit-response histories at 40 percent
retention and 95 percent coverage in every class and sample. The final
conjunct is an alternative palmitate A history honoring the initial PG
aggregate. One finite pair of bounds works across these histories. -/
theorem six :
    ∃ D : ℝ, 1 < D ∧
      (∃ X, Fit 5 D palmA X) ∧ (∃ X, Fit 5 D palmB X) ∧
      (∃ X, Fit 6 D oleA X) ∧ (∃ X, Fit 4 D oleB X) ∧
      (∃ X, Fit 6 D cisA X) ∧ (∃ X, Fit 6 D cisB X) ∧
      ∃ X, Fit 5 D palmA X (Palm.measuredPG / Palm.aggregatePG) ∧
        Palm.Aggregate 1 1 (fun _ => 1) (X 0).pg := by
  obtain ⟨A, B, C, D, E, F⟩ := tested
  have small : (0.95 : ℝ) < 1 := by norm_num
  have low : 0.95 ≤ Palm.measuredPG / Palm.aggregatePG := by
    norm_num [Palm.measuredPG, Palm.aggregatePG]
  have high : Palm.measuredPG / Palm.aggregatePG < 1 := by
    norm_num [Palm.measuredPG, Palm.aggregatePG]
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_gt_atTop (1 : ℝ), run palmA_pos A le_rfl small,
    run palmB_pos B le_rfl small, run oleA_pos C le_rfl small, run oleB_pos D le_rfl small,
    run cisA_pos E le_rfl small, run cisB_pos F le_rfl small,
    run palmA_pos A low high] with d hd a b c e f g h
  exact ⟨hd, ⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩, ⟨_, e⟩, ⟨_, f⟩, ⟨_, g⟩, _, h, aggregate⟩

end
end LipidTiming.HighCoverage
