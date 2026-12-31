import LipidTiming.Sharp

/-! # Bracketing the common ceiling D=H near the cutoff

Each observation is exact here. The nine- and five-label calculations
give brackets, without an assertion of optimality. The smaller panels
are treated as incomplete in their own right. -/

namespace LipidTiming
noncomputable section

variable {ι : Type*} [Fintype ι] {r : ℕ → ℝ} {D E : ℝ} {m : ℕ → Row ι}

private theorem expand {x y : ℝ} (h : Between E x y) (le : E ≤ D) : Between D x y :=
  ⟨h.1, h.2.1, h.2.2.1.trans_le (mul_le_mul_of_nonneg_right le h.2.1.le),
    h.2.2.2.trans_le (mul_le_mul_of_nonneg_right le h.1.le)⟩

private theorem above (hd : 1 < D) (le : E ≤ trade D D) (hr : Prescribed 5 r)
    (inc : ∃ (a b : ι → ℝ) (X : ℕ → Row ι),
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ t ≤ 5, Positive (X t) ∧ Seen 1 a b (m t) (X t)) ∧
      ∀ t < 5, Increases E (X t) (X (t+1))) :
    Fits 5 1 D D m r := by
  obtain ⟨a,b,X,ha,hb,hx,steps⟩ := inc
  obtain ⟨_,_,fit⟩ := of_increments hd hd hr (m := m) (k := 1)
    ⟨a,b,X,ha,hb,hx,fun t ht i => expand (steps t ht i) le⟩
  exact fit.fits

private theorem below (hd : 1 ≤ D) (le : trade D D ≤ E)
    (no : ¬ Bounded 5 (factor 0) E m) : ¬ Fits 5 1 D D m r := by
  intro fit
  exact no ((fit.necessary hd hd).weaken one_pos (by norm_num [factor]) le)

namespace Palm

theorem ten (hr : Prescribed 5 r) :
    ¬ Fits 5 1 2.311 2.311 palmA r ∧ Fits 5 1 2.312 2.312 palmA r := by
  rw [← show factor 0 = 1 by norm_num [factor],
    sharp le_rfl (by norm_num) (by norm_num) (by norm_num) hr,
    sharp le_rfl (by norm_num) (by norm_num) (by norm_num) hr]
  constructor
  · exact not_lt.mpr (le_trans (by norm_num [factor,trade]) bounds.1.le)
  · exact bounds.2.trans_le (by norm_num [factor,trade])

theorem nine (hr : Prescribed 5 r) :
    ¬ Fits 5 1 1.725 1.725 (pullback dropOne palmA) r ∧
    Fits 5 1 1.727 1.727 (pullback dropOne palmA) r :=
  ⟨below (by norm_num) (by norm_num [trade]) Limits.nine_precise,
   above (by norm_num) (by norm_num [trade]) hr Selected.nine⟩

theorem five_panel (hr : Prescribed 5 r) :
    ¬ Fits 5 1 1.553 1.553 (pullback five palmA) r ∧
    Fits 5 1 1.555 1.555 (pullback five palmA) r :=
  ⟨below (by norm_num) (by norm_num [trade]) Limits.five_exact,
   above (by norm_num) (by norm_num [trade]) hr Selected.five⟩

end Palm
end
end LipidTiming
