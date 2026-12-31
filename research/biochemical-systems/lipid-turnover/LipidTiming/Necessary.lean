import LipidTiming.Flow
import LipidTiming.Trade

/-! # What time variation can and cannot explain

If the densities differ by at most D and a source coordinate varies
by at most H within each gap, its effective contributions differ by at
most (DH+1)/(D+H). Both comparisons allow zero values.
-/

namespace LipidTiming
noncomputable section

open Set MeasureTheory intervalIntegral

variable {ι : Type*} [Fintype ι] {r D H k : ℝ} {a b : ι → ℝ} {x y : Row ι}

private theorem timing_bound {p q : Clock r} {z : ℝ → ℝ}
    (hc : ContinuousOn z unit) (hz : ∀ t ∈ unit, 0 ≤ z t)
    (bound : ∀ t ∈ unit, p.f t ≤ D * q.f t) :
    (∫ t in (0 : ℝ)..1, p.f t * z t) ≤ D * (∫ t in (0 : ℝ)..1, q.f t * z t) := by
  rw [← intervalIntegral.integral_const_mul]
  exact integral_mono_on zero_le_one
    ((p.smooth.mul hc).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_const.mul (q.smooth.mul hc)).intervalIntegrable_of_Icc zero_le_one)
    (fun t ht => by
      rw [← mul_assoc D]
      exact mul_le_mul_of_nonneg_right (bound t ht) (hz t ht))

private theorem both_bounds {p q : Clock r} {z : ℝ → ℝ} {l : ℝ}
    (hd : 1 ≤ D) (hh : 1 ≤ H) (hc : ContinuousOn z unit)
    (hz : ∀ t ∈ unit, l ≤ z t ∧ z t ≤ H*l)
    (bound : ∀ t ∈ unit, p.f t ≤ D * q.f t ∧ q.f t ≤ D * p.f t) :
    (∫ t in (0 : ℝ)..1, p.f t * z t) ≤ trade D H * (∫ t in (0 : ℝ)..1, q.f t * z t) := by
  have P := (p.smooth.mul hc).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have Q := (q.smooth.mul hc).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have f := p.smooth.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have g := q.smooth.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have M := integral_mono_on zero_le_one
    ((P.const_mul (D+H)).sub (Q.const_mul (D*H+1)))
    ((f.sub g).const_mul (H*(D+1)*l))
    (fun t ht => local_trade (bound t ht).1 (bound t ht).2
      (hz t ht).1 (hz t ht).2 (zero_le_one.trans hh))
  rw [integral_sub (P.const_mul _) (Q.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sub f g, p.mass, q.mass,
    sub_self, mul_zero] at M
  simp only [Pi.mul_apply] at M
  unfold trade
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < D+H by linarith)]
  linarith only [M]

private theorem contribution_nonneg {z : ℝ → ι → ℝ} {a b : ι → ℝ} {p : Clock r}
    (c : Course p z a b) (i : ι) (h : ContinuousOn (fun t => z t i) unit)
    (hz : ∀ t ∈ unit, Pool (z t)) : 0 ≤ b i - r * a i := by
  rw [← c.incoming i h]
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg (p.rising t ht) ((hz t ht).1 i)

theorem Gap.timing (g : Gap r x y) (skew : g.Skew D) : Comparable D r x y := by
  intro i
  refine ⟨contribution_nonneg g.first i (g.continuous i) g.source,
    contribution_nonneg g.second i (g.continuous i) g.source, ?_⟩
  rw [← g.first.incoming i (g.continuous i), ← g.second.incoming i (g.continuous i)]
  have pos := fun t (ht : t ∈ unit) => (g.source t ht).1 i
  exact ⟨timing_bound (p := g.pe) (q := g.pg) (g.continuous i) pos (fun t ht => (skew t ht).1),
    timing_bound (p := g.pg) (q := g.pe) (g.continuous i) pos (fun t ht => (skew t ht).2)⟩

theorem Gap.joint (g : Gap r x y) (hd : 1 ≤ D) (hh : 1 ≤ H) (skew : g.Skew D)
    (rng : g.Range H) : Comparable (trade D H) r x y := by
  intro i
  obtain ⟨l, _, hl⟩ := rng i
  refine ⟨contribution_nonneg g.first i (g.continuous i) g.source,
    contribution_nonneg g.second i (g.continuous i) g.source, ?_⟩
  rw [← g.first.incoming i (g.continuous i), ← g.second.incoming i (g.continuous i)]
  exact ⟨both_bounds (p := g.pe) (q := g.pg) hd hh (g.continuous i) hl skew,
    both_bounds (p := g.pg) (q := g.pe) hd hh (g.continuous i) hl (fun t ht => (skew t ht).symm)⟩

theorem Clock.bounds (p : Clock r) : 0 < r ∧ r ≤ 1 := by
  have P := p.pos 0 (left_mem_Icc.mpr zero_le_one)
  rw [p.start] at P
  have Q := intervalIntegral.integral_nonneg (μ := volume) zero_le_one p.rising
  rw [p.mass] at Q
  exact ⟨P, sub_nonneg.mp Q⟩

/-- A sampled trajectory. Gains are constant throughout the run.
Both classes have the prescribed retention in each gap. -/
def Fits (n : ℕ) (k D H : ℝ) (m : ℕ → Row ι) (ret : ℕ → ℝ) : Prop :=
  ∃ (a b : ι → ℝ) (X : ℕ → Row ι),
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
    (∀ t ≤ n, Composition (X t) ∧ Seen k a b (m t) (X t)) ∧
    ∀ t < n, ∃ g : Gap (ret t) (X t) (X (t+1)), g.Skew D ∧ g.Range H

variable {n : ℕ} {m : ℕ → Row ι} {ret : ℕ → ℝ}

theorem Fits.necessary (h : Fits n k D H m ret) (hd : 1 ≤ D) (hh : 1 ≤ H) :
    Bounded n k (trade D H) m := by
  obtain ⟨a, b, X, ha, hb, hx, G⟩ := h
  refine ⟨a, b, X, ret, ha, hb, hx, ?_⟩
  intro t ht
  obtain ⟨g, skew, rng⟩ := G t ht
  exact ⟨g.pe.bounds.1, g.pe.bounds.2, g.joint hd hh skew rng⟩

theorem Fits.timing (h : Fits n k D H m ret) : Bounded n k D m := by
  obtain ⟨a, b, X, ha, hb, hx, G⟩ := h
  refine ⟨a, b, X, ret, ha, hb, hx, ?_⟩
  intro t ht
  obtain ⟨g, skew, _⟩ := G t ht
  exact ⟨g.pe.bounds.1, g.pe.bounds.2, g.timing skew⟩

end
end LipidTiming
