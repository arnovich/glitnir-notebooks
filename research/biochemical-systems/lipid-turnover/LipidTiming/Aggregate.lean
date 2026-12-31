import Mathlib.Algebra.BigOperators.Fin
import LipidTiming.Coverage

/-! # What an aggregate PG signal could add

The minute-one class reading is cell CL6 of the palmitate PL sheet.
Both signal sums use the units of (palmA 0).pg, i.e. the recorded
decimals multiplied by ten to the thirteenth power. Source and
attribution as in Rows. The assumption that this aggregate accounts
for every PG molecule is additional and cannot be verified from
the ten signals. -/

namespace LipidTiming.Palm
noncomputable section

def measuredPG : ℝ := 56828490987700001213
def aggregatePG : ℝ := 58152035388599997000

theorem measured_sum : (∑ i, (palmA 0).pg i) = measuredPG := by
  norm_num [Fin.sum_univ_succ, palmA, palmAInts, Integers.read, measuredPG]

/-- At the first sample, all ten signals and the aggregate have
the same scale and relative error allowance. The unmeasured part
has average response u. The per-molecule average response of the
ten measured channels is at most J times u. -/
def Aggregate (k J : ℝ) (b x : Fin 10 → ℝ) : Prop :=
  ∃ w u : ℝ, 0 < w ∧ 0 < u ∧
    (∀ i, w * (palmA 0).pg i ≤ b i * x i ∧ b i * x i ≤ k * (w * (palmA 0).pg i)) ∧
    w * aggregatePG ≤ (∑ i, b i * x i) + u * (1 - ∑ i, x i) ∧
    (∑ i, b i * x i) + u * (1 - ∑ i, x i) ≤ k * (w * aggregatePG) ∧
    (∑ i, b i * x i) ≤ J * u * (∑ i, x i)

variable {k J : ℝ} {a b : Fin 10 → ℝ} {x : Fin 10 → ℝ}
  {X : ℕ → Row (Fin 10)} {r : ℕ → ℝ}

/-- The aggregate can constrain the hidden part of the class. -/
theorem Aggregate.ratio (obs : Aggregate k J b x)
    (hj : 0 ≤ J) (hx : Pool x) :
    measuredPG * (1 - ∑ i, x i) ≤ J * (k * aggregatePG - measuredPG) * (∑ i, x i) := by
  obtain ⟨w,u,hw,_,box,_,total,resp⟩ := obs
  have m : w * measuredPG ≤ ∑ i, b i * x i := by
    rw [← measured_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (box i).1
  have gap : u * (1 - ∑ i, x i) ≤ w * (k * aggregatePG - measuredPG) := by
    linarith only [m,total]
  have pos := Finset.sum_nonneg (s := Finset.univ) fun i _ => hx.1 i
  apply (mul_le_mul_iff_right₀ hw).mp
  linarith only [mul_le_mul_of_nonneg_right (m.trans resp) (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_right gap (mul_nonneg hj pos)]

def ceiling (k J : ℝ) : ℝ :=
  0.263 * k^5 * (measuredPG + J * (k * aggregatePG - measuredPG)) / measuredPG

theorem retention_bound (hk : 1 ≤ k) (hj : 0 ≤ J)
    (hx : ∀ t ≤ 5, Composition (X t) ∧ Seen k a b (palmA t) (X t))
    (G : ∀ t < 5, Nonempty (Gap (r t) (X t) (X (t+1))))
    (obs : Aggregate k J b (X 0).pg) :
    r 0 * r 1 * r 2 * r 3 * r 4 ≤ ceiling k J := by
  have comp := (hx 0 (by decide)).1
  have ratio := obs.ratio hj ⟨fun i => (comp.1 i).2.le,comp.2.2⟩
  have pos (t : ℕ) (ht : t < 5) := (G t ht).some.pe.bounds.1
  have p := mul_pos (mul_pos (mul_pos (mul_pos (pos 0 (by decide)) (pos 1 (by decide)))
    (pos 2 (by decide))) (pos 3 (by decide))) (pos 4 (by decide))
  have s : 0 < measuredPG := by norm_num [measuredPG]
  have gap : 0 ≤ k * aggregatePG - measuredPG := by
    norm_num [aggregatePG, measuredPG]
    linarith only [hk]
  have c := add_nonneg s.le (mul_nonneg hj gap)
  rw [ceiling, le_div_iff₀ s]
  linarith only [mul_le_mul_of_nonneg_left ratio p.le,
    mul_le_mul_of_nonneg_right (pg_coverage hx G) c]

/-- Illustrative response spreads. The aggregate receives the same
independent error allowance as each feature. -/
theorem examples :
    ceiling (factor 0) 10 < 0.325 ∧
    ceiling (factor 0.01) 10 < 0.419 ∧
    ceiling (factor 0.02) 10 < 0.531 ∧
    ceiling (factor 0) 38 < 0.5 := by
  norm_num [ceiling, factor, measuredPG, aggregatePG]

end
end LipidTiming.Palm
