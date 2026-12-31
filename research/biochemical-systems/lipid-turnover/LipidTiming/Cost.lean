import Mathlib.Algebra.BigOperators.Fin
import LipidTiming.Necessary
import LipidTiming.Rows

/-! # The cost of one fixed high-coverage interpretation

At fixed gains and coverage the normalized rows determine each
increase. In the first palmitate series the weak 14:0/17:1 signal
in PG nearly exhausts its possible decrease from minutes 2 to 5.
The two corresponding increases then differ by a large factor. -/

namespace LipidTiming.Palm

def UniformReading (t : ℕ) (x : Row (Fin 10)) : Prop :=
  Seen 1 (fun _ => 1) (fun _ => 1) (palmA t) x ∧
  (∑ i, x.pe i) = 0.95 ∧ (∑ i, x.pg i) = 0.95

private theorem fixed {w : ℝ} {m x : Fin 10 → ℝ}
    (scale : ∀ i, w * m i = x i) (total : (∑ i, x i) = 0.95) :
    x 1 * (∑ i, m i) = 0.95 * m 1 := by
  have eq : w * (∑ i, m i) = 0.95 := by
    rw [Finset.mul_sum]
    simp_rw [scale]
    exact total
  rw [← scale 1, ← eq]
  ring

private theorem signal {t : ℕ} {x : Row (Fin 10)} (h : UniformReading t x) :
    x.pe 1 * (∑ i, (palmA t).pe i) = 0.95 * (palmA t).pe 1 ∧
    x.pg 1 * (∑ i, (palmA t).pg i) = 0.95 * (palmA t).pg 1 := by
  obtain ⟨⟨v,w,_,_,box⟩,pe,pg⟩ := h
  simp only [one_mul] at box
  exact ⟨fixed (w := v) (fun i => le_antisymm (box i).1.1 (box i).1.2) pe,
    fixed (w := w) (fun i => le_antisymm (box i).2.1 (box i).2.2) pg⟩

theorem cost {x y : Row (Fin 10)} {D H : ℝ}
    (first : UniformReading 1 x) (second : UniformReading 2 y)
    (g : Gap 0.4 x y) (hd : 1 ≤ D) (hh : 1 ≤ H)
    (timing : g.Skew D) (source : g.Range H) : 123.506 < trade D H := by
  obtain ⟨a,b⟩ := signal first
  obtain ⟨c,d⟩ := signal second
  norm_num [Fin.sum_univ_succ, palmA, palmAInts, Integers.read] at a b c d
  have bound := g.joint hd hh timing source 1
  by_contra! h
  linarith only [a,b,c,d,bound.2.2.1,mul_le_mul_of_nonneg_right h bound.2.1]

end LipidTiming.Palm
