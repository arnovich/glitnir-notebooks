import LipidTiming.Sharp

/-! # An integrated blend and an instantaneous source differ

At the same 5% sensitivity allowance, demanding the same effective
incoming composition in PE and PG fails. A shared instantaneous
source suffices even with twofold ceilings. No sharp threshold is
claimed at this error. -/

namespace LipidTiming
noncomputable section

/-- The mixture model with just one incoming composition per gap. -/
def Common (n : ℕ) (k : ℝ) (m : ℕ → Row (Fin 10)) : Prop :=
  ∃ (a b : Fin 10 → ℝ) (X : ℕ → Row (Fin 10)) (r : ℕ → ℝ),
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
    (∀ t ≤ n, Composition (X t) ∧ Seen k a b (m t) (X t)) ∧
    ∀ t < n, 0 < r t ∧ r t ≤ 1 ∧ ∃ z, Pool z ∧ Replaced (r t) (X t) (X (t+1)) ⟨z,z⟩

theorem Common.bound {n : ℕ} {k : ℝ} {m : ℕ → Row (Fin 10)} (h : Common n k m) :
    Bounded n k 1 m := by
  obtain ⟨a,b,X,r,ha,hb,hx,step⟩ := h
  refine ⟨a,b,X,r,ha,hb,hx,fun t ht => ?_⟩
  obtain ⟨pos,hi,z,hz,eq⟩ := step t ht
  refine ⟨pos,hi,fun i => ?_⟩
  rw [(eq i).1, (eq i).2, add_sub_cancel_left, add_sub_cancel_left, one_mul]
  have low := mul_nonneg (sub_nonneg.mpr hi) (hz.1 i)
  exact ⟨low,low,le_rfl,le_rfl⟩

namespace Palm

theorem five_percent_lower : ¬ Bounded 5 (factor 0.05) 1.01 palmA := by
  intro fit
  obtain ⟨a,b,v,w,pos,gap⟩ := fit.diagnostic (by norm_num)
  obtain ⟨v₀, w₀⟩ := pos 0 (by decide)
  obtain ⟨v₁, w₁⟩ := pos 1 (by decide)
  obtain ⟨v₅, w₅⟩ := pos 5 le_rfl
  have x := gap 0 1 (by decide) (by decide)
  have y := gap 1 5 (by decide) le_rfl
  have xe := x.pe 9
  have xg := x.pg 2
  have g₁ := (gap 1 2 (by decide) (by decide)).pg 1
  have g₂ := (gap 2 4 (by decide) (by decide)).pg 8
  have g₃ := (gap 4 5 (by decide) le_rfl).pg 1
  norm_num [palmA, palmAInts, Integers.read, factor] at xe xg g₁ g₂ g₃
  have c := x.cross y 3 (Or.inl (by
    norm_num [palmA, palmAInts, Integers.read, factor]
    linarith only [xe, v₀]))
  have d := y.cross x 1 (Or.inr (by
    norm_num [palmA, palmAInts, Integers.read, factor]
    linarith only [xg, w₀]))
  norm_num [palmA, palmAInts, Integers.read, factor] at c d
  linarith only [c, d, mul_pos v₁ w₀, mul_pos v₁ w₁, mul_pos v₅ w₀,
    mul_le_mul_of_nonneg_right xe w₁.le, mul_le_mul_of_nonneg_right xe w₅.le,
    mul_le_mul_of_nonneg_right g₁ v₀.le, mul_le_mul_of_nonneg_right g₂ v₀.le,
    mul_le_mul_of_nonneg_right g₃ v₀.le]

theorem at_five_percent {r : ℕ → ℝ} (hr : Prescribed 5 r) :
    ¬ Common 5 (factor 0.05) palmA ∧ ∃ a b, History 5 (factor 0.05) 2 2 a b palmA r := by
  refine ⟨fun h => five_percent_lower
    (h.bound.weaken (by norm_num [factor]) le_rfl (by norm_num)), ?_⟩
  have test : cutoff < factor 0.05 * trade 2 2 :=
    bounds.2.trans_le (by norm_num [factor, trade])
  exact (sufficient test).history (by norm_num [factor]) (by norm_num)
    (by norm_num) palmA_pos hr

end Palm
end
end LipidTiming
