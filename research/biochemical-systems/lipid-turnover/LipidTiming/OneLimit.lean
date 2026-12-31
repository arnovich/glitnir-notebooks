import LipidTiming.Sharp

/-! # Constraining only the clock or only the incoming composition

An unconstrained source may vanish. Unconstrained inflow profiles
need not even have the same support. No finite bound on the other
quantity is assumed in the necessary direction. -/

namespace LipidTiming
noncomputable section

open MeasureTheory intervalIntegral

variable {ι : Type*} [Fintype ι] {r H : ℝ} {x y : Row ι}

private theorem within_range {p : Clock r} {z : ℝ → ℝ} {l : ℝ}
    (hc : ContinuousOn z unit) (hz : ∀ t ∈ unit, l ≤ z t ∧ z t ≤ H*l) :
    l * (1-r) ≤ (∫ t in (0 : ℝ)..1, p.f t * z t) ∧
    (∫ t in (0 : ℝ)..1, p.f t * z t) ≤ H*(l * (1-r)) := by
  have int := (p.smooth.mul hc).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have f := p.smooth.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [← p.mass, ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · exact integral_mono_on zero_le_one (f.const_mul l) int fun t ht => by
      rw [mul_comm l]
      exact mul_le_mul_of_nonneg_left (hz t ht).1 (p.rising t ht)
  · exact integral_mono_on zero_le_one int (f.const_mul (H*l)) fun t ht => by
      rw [mul_comm (H*l)]
      exact mul_le_mul_of_nonneg_left (hz t ht).2 (p.rising t ht)

theorem Gap.by_source (g : Gap r x y) (hh : 0 ≤ H) (rng : g.Range H) : Comparable H r x y := by
  intro i
  obtain ⟨l, hl, h⟩ := rng i
  have P := within_range (p := g.pe) (g.continuous i) h
  have Q := within_range (p := g.pg) (g.continuous i) h
  have pos := mul_nonneg hl (sub_nonneg.mpr g.pe.bounds.2)
  rw [← g.first.incoming i (g.continuous i), ← g.second.incoming i (g.continuous i)]
  exact ⟨pos.trans P.1, pos.trans Q.1,
    P.2.trans (mul_le_mul_of_nonneg_left Q.1 hh), Q.2.trans (mul_le_mul_of_nonneg_left P.1 hh)⟩

/-- Apply just one restriction to every gap. -/
def Possible (n : ℕ) (k : ℝ) (m : ℕ → Row ι) (ret : ℕ → ℝ)
    (test : ∀ {s : ℝ} {x y : Row ι}, Gap s x y → Prop) : Prop :=
  ∃ (a b : ι → ℝ) (X : ℕ → Row ι),
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
    (∀ t ≤ n, Composition (X t) ∧ Seen k a b (m t) (X t)) ∧
    ∀ t < n, ∃ g : Gap (ret t) (X t) (X (t+1)), test g

variable {n : ℕ} {k C : ℝ} {m : ℕ → Row ι} {ret : ℕ → ℝ}
  {test : ∀ {s : ℝ} {x y : Row ι}, Gap s x y → Prop}

theorem Possible.bound (h : Possible n k m ret test)
    (compare : ∀ {s : ℝ} {x y : Row ι} (g : Gap s x y), test g → Comparable C s x y) :
    Bounded n k C m := by
  obtain ⟨a,b,X,ha,hb,hx,G⟩ := h
  refine ⟨a,b,X,ret,ha,hb,hx,fun t ht => ?_⟩
  obtain ⟨g,hg⟩ := G t ht
  exact ⟨g.pe.bounds.1,g.pe.bounds.2,compare g hg⟩

namespace Palm

variable {ε : ℝ}

private theorem other (hc : 1 ≤ C) (h : cutoff < k*C) :
    ∃ B : ℝ, 1 ≤ B ∧ cutoff < k * trade C B := by
  obtain ⟨B,hB⟩ := exists_gt (max 1 ((cutoff*C-k)/(k*C-cutoff)))
  obtain ⟨lo,hi⟩ := max_lt_iff.mp hB
  have large := (div_lt_iff₀ (sub_pos.mpr h)).mp hi
  refine ⟨B, lo.le, ?_⟩
  rw [trade, ← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < C+B)]
  linarith only [large]

theorem timing_iff (he : 0 ≤ ε) (he' : ε ≤ 0.03) (hc : 1 ≤ C) (hr : Prescribed 5 ret) :
    Possible 5 (factor ε) palmA ret (fun g => g.Skew C) ↔ cutoff < factor ε * C := by
  constructor
  · intro h
    exact necessary (zero_lt_one.trans_le (factor_one he (by linarith)))
      (factor_mono he' (by norm_num)) (zero_le_one.trans hc) (h.bound fun g => g.timing)
  · intro h
    obtain ⟨B,hB,mul⟩ := other hc h
    obtain ⟨a,b,X,ha,hb,hx,G⟩ := (sharp he he' hc hB hr).mpr mul
    refine ⟨a,b,X,ha,hb,hx,fun t ht => ?_⟩
    obtain ⟨g,skew,_⟩ := G t ht
    exact ⟨g,skew⟩

theorem source_iff (he : 0 ≤ ε) (he' : ε ≤ 0.03) (hc : 1 ≤ C) (hr : Prescribed 5 ret) :
    Possible 5 (factor ε) palmA ret (fun g => g.Range C) ↔ cutoff < factor ε * C := by
  constructor
  · intro h
    exact necessary (zero_lt_one.trans_le (factor_one he (by linarith)))
      (factor_mono he' (by norm_num)) (zero_le_one.trans hc)
      (h.bound fun g => g.by_source (zero_le_one.trans hc))
  · intro h
    obtain ⟨B,hB,mul⟩ := other hc h
    rw [show trade C B = trade B C by rw [trade, trade, mul_comm C, add_comm C]] at mul
    obtain ⟨a,b,X,ha,hb,hx,G⟩ := (sharp he he' hB hc hr).mpr mul
    refine ⟨a,b,X,ha,hb,hx,fun t ht => ?_⟩
    obtain ⟨g,_,rng⟩ := G t ht
    exact ⟨g,rng⟩

end Palm
end
end LipidTiming
