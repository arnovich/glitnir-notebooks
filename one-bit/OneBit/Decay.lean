import MissingBit

/-! # Exponential comparison on an observation window

Only the comparison curve needs to be differentiable. The measured quantity
is continuous and satisfies an integral balance. Its rate can jump, and a
bound on the open interval suffices to control the two endpoint values.
-/

namespace OneBit
open Set MissingBit

variable {f r : ℝ → ℝ} {a b k c : ℝ}

/-- After the last time the path is above the curve, compare their increments. -/
private theorem compare_curve (h : Balance f r) (ha : a ∈ horizon) (hb : b ∈ horizon)
    (hab : a ≤ b) {g v : ℝ → ℝ} (hg : Continuous g) (hv : Continuous v)
    (deriv : ∀ t, HasDerivAt g (v t) t) (initial : g a ≤ f a)
    (rate : ∀ t ∈ Ioo a b, f t < g t → v t ≤ r t) : g b ≤ f b := by
  have sub : Icc a b ⊆ horizon := Icc_subset_Icc ha.1 hb.2
  have cont : ContinuousOn (fun t => f t - g t) (Icc a b) :=
    (h.cont.mono sub).sub hg.continuousOn
  have compact := cont.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
  obtain ⟨s, hs, last⟩ := compact.exists_isGreatest
    ⟨a, left_mem_Icc.mpr hab, sub_nonneg.mpr initial⟩
  have start : g s ≤ f s := sub_nonneg.mp hs.2
  have gap (t : ℝ) (ht : t ∈ Ioo s b) : v t ≤ r t := by
    have ht' : t ∈ Ioo a b := ⟨hs.1.1.trans_lt ht.1, ht.2⟩
    apply rate t ht'
    exact lt_of_not_ge fun hge =>
      ht.1.not_ge (last ⟨Ioo_subset_Icc_self ht', sub_nonneg.mpr hge⟩)
  have change := intervalIntegral.integral_mono_on_of_le_Ioo hs.1.2
    (hv.intervalIntegrable s b)
    (h.integrable.mono_set (within_horizon (sub hs.1) hb)) gap
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => deriv t) (hv.intervalIntegrable s b), ← h.change s (sub hs.1) b hb] at change
  linarith

/-- A lower bound on the rate gives a lower bound at the end of the window. -/
theorem decay_lower (h : Balance f r) (ha : a ∈ horizon) (hb : b ∈ horizon) (hab : a ≤ b)
    (hk : 0 ≤ k) (slope : ∀ t ∈ Ioo a b, k * (c - f t) ≤ r t) :
    c + (f a - c) * Real.exp (-k * (b - a)) ≤ f b := by
  let g (t : ℝ) := c + (f a - c) * Real.exp (-k * (t - a))
  have hg : Continuous g := by unfold g; fun_prop
  have deriv (t : ℝ) : HasDerivAt g (k * (c - g t)) t := by
    have hd := ((hasDerivAt_id' t).sub_const a).const_mul (-k)
    convert (hd.exp.const_mul (f a - c)).const_add c using 1
    unfold g
    ring
  refine compare_curve h ha hb hab hg (v := fun t => k * (c - g t))
    (by fun_prop) deriv (by simp [g]) ?_
  intro t ht hlt
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hlt.le c) hk).trans (slope t ht)

/-- Negating the balance gives the matching upper estimate. -/
theorem decay_upper (h : Balance f r) (ha : a ∈ horizon) (hb : b ∈ horizon) (hab : a ≤ b)
    (hk : 0 ≤ k) (slope : ∀ t ∈ Ioo a b, r t ≤ k * (c - f t)) :
    f b ≤ c + (f a - c) * Real.exp (-k * (b - a)) := by
  have bound := decay_lower (h.mul (-1)) (c := -c) ha hb hab hk
    (fun t ht => by linarith [slope t ht])
  linarith

/-- Invert a positive partial sum of the exponential series for an exact upper bound. -/
theorem exp_bound (x : ℝ) (n : ℕ) (hx : 0 ≤ x) (hn : 0 < n) :
    Real.exp (-x) ≤ 1 / (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le ?_ (Real.sum_le_exp_of_nonneg hx n)
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨0, Finset.mem_range.mpr hn, by simp⟩

end OneBit
