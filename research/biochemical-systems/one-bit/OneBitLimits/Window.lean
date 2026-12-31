import MissingBit

/-! # A common schedule cannot keep both levels in the band for long

Compare the gap D with the solution of z' = A − B z, beginning
with z(S) = D(S). The inequality only needs to hold inside the
tracking window. The argument integrates rates on open intervals.
-/

namespace OneBitLimits
open MissingBit Set

private theorem floor_on {f r : ℝ → ℝ} {S T A : ℝ} (bal : Balance f r)
    (hs : S ∈ horizon) (ht : T ∈ horizon) (hst : S ≤ T) (base : A ≤ f S)
    (rate : ∀ t ∈ Ioo S T, f t < A → 0 ≤ r t) : A ≤ f T := by
  have sub : Icc S T ⊆ horizon := Icc_subset_Icc hs.1 ht.2
  have compact := (bal.cont.mono sub).upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc A
  have visits : (Icc S T ∩ f ⁻¹' Ici A).Nonempty := ⟨S, ⟨le_rfl, hst⟩, base⟩
  obtain ⟨a, ha, last⟩ := compact.exists_isGreatest visits
  have slope := bal.gain (δ := 0) (sub ha.1) ht ha.1.2 (by
    intro t h
    have h' : t ∈ Ioo S T := ⟨ha.1.1.trans_lt h.1, h.2⟩
    exact rate t h' (lt_of_not_ge fun hge =>
      (not_le_of_gt h.1) (last ⟨Ioo_subset_Icc_self h', hge⟩)))
  have : A ≤ f a := ha.2
  linarith

/-- An exact comparison law derived from an integral balance. -/
theorem gap_exp_compare {f r : ℝ → ℝ} {S T A B : ℝ} (bal : Balance f r)
    (hs : S ∈ horizon) (ht : T ∈ horizon) (hst : S ≤ T) (hb : 0 ≤ B)
    (rate : ∀ t ∈ Ioo S T, A - B * f t ≤ r t) :
    (A - B * f T) * Real.exp (B * (T - S)) ≤ A - B * f S := by
  let g (t : ℝ) := (A - B * f S) * Real.exp (-B * (t - S))
  have gc : Continuous g := by unfold g; fun_prop
  have gc' : Continuous (fun t => -B * g t) := continuous_const.mul gc
  have bg : Balance g (fun t => -B * g t) := by
    refine ⟨gc.continuousOn, gc'.intervalIntegrable _ _, ?_⟩
    intro a _ b _
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (gc'.intervalIntegrable _ _)
    intro x _
    unfold g
    convert (((((hasDerivAt_id' x).sub_const S).const_mul (-B)).exp).const_mul
      (A - B * f S)) using 1
    ring
  have baseline : A ≤ B * f S + g S := by simp [g]
  have barrier := floor_on ((bal.mul B).add bg) hs ht hst baseline (by
    intro t ht' h
    change B * f t + g t < A at h
    linarith [mul_nonneg hb (show 0 ≤ r t - g t by linarith [rate t ht'])])
  have lower : A - B * f T ≤ g T := by linarith
  rw [show g T = (A - B * f S) / Real.exp (B * (T - S)) by
    simp [g, neg_mul, Real.exp_neg, div_eq_mul_inv]] at lower
  exact (le_div_iff₀ (Real.exp_pos _)).mp lower

/-- Both levels in range force an exponentially increasing obstruction.
The right hand side retains the initial separation at S. -/
theorem common_window_exp {p : Plant} {x₀ : State} {α τ S T : ℝ} {v : ℝ → ℝ}
    {x y : ℝ → State} (hi : Initial x₀) (hα : α ∈ Icc (1881 / 2000) (101 / 100))
    (hτ : τ ∈ Icc 1 2) (hv : Schedule v) (hx : Run p (load α τ false) (fixed v) x₀ x)
    (hy : Run p (load α τ true) (fixed v) x₀ y) (hs : S ∈ Icc (3 : ℝ) 4)
    (ht : T ∈ Icc S 25) (h0 : Band x S T) (h1 : Band y S T) :
    0 ≤ x S 3 - y S 3 ∧
    (1881 / 2600 - 531 / 500 * (2 / 5)) * Real.exp (531 / 500 * (T - S)) ≤
      1881 / 2600 - 531 / 500 * (x S 3 - y S 3) := by
  have hd := demand_load hα τ false
  have he := demand_load hα τ true
  have py := hy.bounds he hv.policy hi
  have eq := common_upstream p hd hv.policy hx.toIntegralSolution hy.toIntegralSolution
    (hx.bounds hd hv.policy hi) py
  let D (t : ℝ) := x t 3 - y t 3
  let r (t : ℝ) := removal p (load α τ true t) (y t 3) - (p.b + growth p (y t)) * D t
  let q (t : ℝ) := rhs p (load α τ false) (fixed v) t (x t) 3 +
    -1 * rhs p (load α τ true) (fixed v) t (y t) 3
  have bal : Balance D q := by
    simpa only [D, q, neg_one_mul, sub_eq_add_neg] using
      (hx.toIntegralSolution.coord 3).add ((hy.toIntegralSolution.coord 3).mul (-1))
  have gap : ∀ t ∈ horizon, q t = r t := by
    intro t ht'
    obtain ⟨hs', _, hE⟩ := eq t ht'
    have hz : load α τ false t = 0 := by simp [load]
    simpa only [D, q, r, rhs, fixed, hz, neg_one_mul, sub_eq_add_neg] using
      gap_identity p (load α τ true t) (v t) (x t) (y t) hs' hE
  have nn : ∀ t ∈ horizon, 0 ≤ D t := by
    apply bal.nonneg
    · intro t ht' h
      rw [gap t ht']
      have loss := (removal_bounds p (he.2 t ht') (py t ht' 3).1).1
      have growth_nn := (growth_bounds p (py t ht')).1
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (by linarith [p.hb.1] : 0 ≤ p.b + growth p (y t)) h.le).trans loss)
    · simp [D, hx.toIntegralSolution.start, hy.toIntegralSolution.start]
  have s : S ∈ horizon := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e : T ∈ horizon := ⟨s.1.trans ht.1, ht.2⟩
  refine ⟨nn S s, ?_⟩
  have bound := gap_exp_compare (A := 1881 / 2600) (B := 531 / 500) bal s e ht.1
    (by norm_num) (by
      intro t ht'
      have h : t ∈ horizon := ⟨s.1.trans ht'.1.le, ht'.2.le.trans e.2⟩
      have active : load α τ true t = α := by
        simp [load, show τ ≤ t by linarith [hτ.2, hs.1, ht'.1]]
      rw [gap t h]; unfold r; rw [active]
      have hrem := removal_floor p hα.1 (h1 t (Ioo_subset_Icc_self ht')).1
      have slope := mul_le_mul_of_nonneg_right
        (show p.b + growth p (y t) ≤ 531 / 500 by linarith [p.hb.2, (growth_bounds p (py t h)).2])
        (nn t h)
      linarith)
  have size : D T ≤ 2 / 5 := by
    unfold D
    linarith [(h0 T (right_mem_Icc.mpr ht.1)).2, (h1 T (right_mem_Icc.mpr ht.1)).1]
  exact (mul_le_mul_of_nonneg_right (by linarith : 1881 / 2600 - 531 / 500 * (2 / 5) ≤
    1881 / 2600 - 531 / 500 * D T) (Real.exp_pos _).le).trans bound

/-- A rational upper bound on the time both histories can stay in range. -/
theorem common_window_bound {p : Plant} {x₀ : State} {α τ S T : ℝ} {v : ℝ → ℝ}
    {x y : ℝ → State} (hi : Initial x₀) (hα : α ∈ Icc (1881 / 2000) (101 / 100))
    (hτ : τ ∈ Icc 1 2) (hv : Schedule v) (hx : Run p (load α τ false) (fixed v) x₀ x)
    (hy : Run p (load α τ true) (fixed v) x₀ y) (hs : S ∈ Icc (3 : ℝ) 4)
    (ht : T ∈ Icc S 25) (h0 : Band x S T) (h1 : Band y S T) :
    T < S + 8331 / 10000 := by
  obtain ⟨nn, bound⟩ := common_window_exp hi hα hτ hv hx hy hs ht h0 h1
  by_contra! h
  have est := (Real.sum_le_exp_of_nonneg
    (show (0 : ℝ) ≤ 531 / 500 * (8331 / 10000) by norm_num) 9).trans
    (Real.exp_le_exp.mpr (show (531 : ℝ) / 500 * (8331 / 10000) ≤ 531 / 500 * (T - S)
      by linarith))
  norm_num [Finset.sum_range_succ, Nat.factorial] at est
  linarith

/-- In particular, waiting another 0.9 time units is impossible. -/
theorem common_window {p : Plant} {x₀ : State} {α τ S T : ℝ} {v : ℝ → ℝ}
    {x y : ℝ → State} (hi : Initial x₀) (hα : α ∈ Icc (1881 / 2000) (101 / 100))
    (hτ : τ ∈ Icc 1 2) (hv : Schedule v) (hx : Run p (load α τ false) (fixed v) x₀ x)
    (hy : Run p (load α τ true) (fixed v) x₀ y) (hs : S ∈ Icc (3 : ℝ) 4)
    (ht : T ∈ Icc S 25) (h0 : Band x S T) (h1 : Band y S T) :
    T < S + 9 / 10 := by
  linarith [common_window_bound hi hα hτ hv hx hy hs ht h0 h1]

end OneBitLimits
