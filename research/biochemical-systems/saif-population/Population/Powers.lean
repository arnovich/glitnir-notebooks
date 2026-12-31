import Mathlib.LinearAlgebra.Lagrange
import Population.Signal

/-! # Exact raw moments with a known support-size bound

If each law has at most n+1 switch times, powers through degree 2n+1
of an injective reading determine every expectation. Interpolate on
the union of the two unknown supports.
-/

namespace Population
open Polynomial Set
noncomputable section

/-- Raw moments through and including degree m. Degree zero is
automatic since both laws have unit mass. -/
def Powers (p q : Mix) (h : Probe) (m : ℕ) : Prop :=
  ∀ j ≤ m, p.mean (fun u => (h u)^j) = q.mean (fun u => (h u)^j)

variable {m n : ℕ} {p q : Mix} {h : Probe}

/-- Matching powers of a centered score also matches raw powers. -/
theorem Powers.reflect (same : Powers p q h m) (b : ℝ) :
    Powers p q (fun t => b-h t) m := by
  have mixed (j i : ℕ) (bound : j+i ≤ m) :
      p.mean (fun t => (b-h t)^j * (h t)^i) = q.mean (fun t => (b-h t)^j * (h t)^i) := by
    induction j generalizing i with
    | zero => simpa only [pow_zero, one_mul] using same i (by omega)
    | succ j ih =>
      let g (i : ℕ) (t : ℝ) := (b-h t)^j * (h t)^i
      have expand (r : Mix) :
          r.mean (fun t => (b-h t)^(j+1) * (h t)^i) = b * r.mean (g i) + -1 * r.mean (g (i+1)) := by
        calc
          _ = r.mean (fun t => b * g i t + -1 * g (i+1) t) :=
            r.congr fun u => by unfold g; ring
          _ = _ := by
            rw [r.add (fun t => b * g i t) (fun t => -1 * g (i+1) t), r.scale, r.scale]
      rw [expand, expand]
      unfold g
      rw [ih i (by omega), ih (i+1) (by omega)]
  intro j hj
  simpa only [pow_zero, mul_one] using mixed j 0 (by omega)

theorem Powers.polynomial (same : Powers p q h m) (P : ℝ[X]) (low : P.natDegree ≤ m) :
    p.mean (fun t => P.eval (h t)) = q.mean (fun t => P.eval (h t)) := by
  have formula (r : Mix) : r.mean (fun t => P.eval (h t)) =
      ∑ i ∈ Finset.range (m+1), P.coeff i * r.mean (fun t => (h t)^i) := by
    have expand (x : ℝ) : P.eval x = ∑ i ∈ Finset.range (m+1), P.coeff i * x^i := by
      exact (congrArg (Polynomial.eval x) (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_iff.mpr low))).trans
        (by simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X])
    simp only [Mix.mean, expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [formula, formula]
  exact Finset.sum_congr rfl fun i hi => by rw [same i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

theorem Powers.determine {D : Set ℝ} (same : Powers p q h (2*n+1))
    (inj : InjOn h D) (hp : p.Supported D) (hq : q.Supported D)
    (ps : p.size ≤ n+1) (qs : q.size ≤ n+1) (f : Probe) :
    p.mean f = q.mean f := by
  let s := Finset.univ.image p.time ∪ Finset.univ.image q.time
  have valid : (s : Set ℝ) ⊆ D := by
    intro a ha
    rcases Finset.mem_union.mp ha with left | right
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp left
      exact hp i
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp right
    exact hq i
  have size : s.card ≤ 2*n+2 := by
    have x : (Finset.univ.image p.time).card ≤ p.size := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (f := p.time) (s := Finset.univ))
    have y : (Finset.univ.image q.time).card ≤ q.size := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (f := q.time) (s := Finset.univ))
    exact (Finset.card_union_le _ _).trans (by omega)
  let P := Lagrange.interpolate s h f
  have low : P.natDegree ≤ 2*n+1 := by
    by_cases z : P = 0
    · simp [z]
    have deg := (natDegree_lt_iff_degree_lt z).mpr (Lagrange.degree_interpolate_lt f (inj.mono valid))
    omega
  have atNode (x : ℝ) (hx : x ∈ s) : P.eval (h x) = f x :=
    Lagrange.eval_interpolate_at_node f (inj.mono valid) hx
  have left : p.mean (fun t => P.eval (h t)) = p.mean f :=
    p.congr fun i => atNode _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have right : q.mean (fun t => P.eval (h t)) = q.mean f :=
    q.congr fun i => atNode _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact left.symm.trans ((same.polynomial P low).trans right)

theorem bounded_support {l c T k : ℝ} (w : Crossing l c T) (kn : 0 ≤ k)
    (hp : p.Supported (Icc l T)) (hq : q.Supported (Icc l T))
    (ps : p.size ≤ n+1) (qs : q.size ≤ n+1)
    (same : Powers p q (report (1+k) T) (2*n+1)) (f : Probe) :
    p.mean f = q.mean f := by
  apply same.determine _ hp hq ps qs f
  intro a ha b hb eq
  apply (w.score_order kn).injOn ha hb
  simp only [score, eq]

end
end Population
