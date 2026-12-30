import MissingBit

/-! # Causality at a single observation

With the same inputs up to an observation, two trajectories have the
same state at that observation. The input values at the observation
itself need not agree. Repeated integration bounds the distance by
a term of the exponential series, as in the Picard argument.
-/

namespace OneBitLimits
open MissingBit Set MeasureTheory

private theorem prefix_power (L t M : ℝ) (n : ℕ) :
    (∫ s in (0 : ℝ)..t, L ^ (n + 1) * s ^ n / n.factorial * M) =
      (L * t) ^ (n + 1) / (n + 1).factorial * M := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, ← mul_div_assoc, div_div]

/-- Every sample up to and including T is independent of the two continuations. -/
theorem prefix_eq {p : Plant} {x₀ : State} {d e v w : ℝ → ℝ} {x y : ℝ → State} {T : ℝ}
    (hi : Initial x₀) (hd : Demand d) (he : Demand e) (hv : Schedule v) (hw : Schedule w)
    (hx : Run p d (fixed v) x₀ x) (hy : Run p e (fixed w) x₀ y) (hT : T ∈ horizon)
    (hde : EqOn d e (Ico 0 T)) (hvw : EqOn v w (Ico 0 T)) : EqOn x y (Icc 0 T) := by
  obtain ⟨L, hlip⟩ := clipped_lipschitz p hd hv.policy
  have sub : Icc 0 T ⊆ horizon := Icc_subset_Icc le_rfl hT.2
  obtain ⟨a, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show horizon.Nonempty from ⟨0, start_mem⟩)
    ((hx.toIntegralSolution.cont.sub hy.toIntegralSolution.cont).norm)
  let M := dist (x a) (y a)
  have estimate : ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T →
      dist (x t) (y t) ≤ ((L : ℝ) * t) ^ n / n.factorial * M := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa [M, dist_eq_norm] using hmax (sub ht)
    | succ n ih =>
      intro t ht
      have interval := within_horizon start_mem (sub ht)
      rw [hx.toIntegralSolution.eqn t (sub ht), hy.toIntegralSolution.eqn t (sub ht),
        dist_eq_norm, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
          (hx.toIntegralSolution.integrable.mono_set interval)
          (hy.toIntegralSolution.integrable.mono_set interval), ← prefix_power]
      apply intervalIntegral.norm_integral_le_of_norm_le ht.1
      · have ae : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp
        refine ae.mono fun s hne hs => ?_
        have hst : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hpre : s ∈ Ico 0 T := ⟨hst.1, lt_of_le_of_ne hst.2 hne⟩
        have h := (hlip s (sub hst)).dist_le_mul (x s) (y s)
        rw [clipped, clipped, clip_eq (hx.bounds hd hv.policy hi s (sub hst)),
          clip_eq (hy.bounds he hw.policy hi s (sub hst))] at h
        rw [← dist_eq_norm]
        simp only [rhs, fixed, hde hpre, hvw hpre] at h ⊢
        refine h.trans ((mul_le_mul_of_nonneg_left (ih s hst) L.coe_nonneg).trans_eq ?_)
        rw [mul_pow, pow_succ (L : ℝ)]
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro t ht
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop ((L : ℝ) * t)).mul_const M
  apply dist_le_zero.mp
  simpa using ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => estimate n t ht)

end OneBitLimits
