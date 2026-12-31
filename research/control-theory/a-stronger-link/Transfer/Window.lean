import Transfer.Chain

/-! # A weighted Picard map on a finite window

This proof treats a globally Lipschitz time-dependent field. Multiplying paths
by a decreasing exponential makes Picard iteration a contraction even on a
long interval. The fixed point is then unweighted to recover the actual ODE.
The field only needs a uniform Lipschitz bound on this time window. -/
namespace Chain.Window
open Set MeasureTheory
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l r : ℝ} {f : ℝ → E → E}

private def actual (h : l ≤ r) (L : ℝ) (u : C(Icc l r, E)) (t : ℝ) : E :=
  Real.exp (L*t) • u (projIcc l r h t)

private theorem integrand (h : l ≤ r) (L : ℝ) (hc : Continuous (Function.uncurry f))
    (u : C(Icc l r, E)) : Continuous (fun t => f t (actual h L u t)) := by
  have H : Continuous (actual h L u) :=
    (continuous_const.mul continuous_id).rexp.smul (u.continuous.comp continuous_projIcc)
  exact hc.comp (continuous_id.prodMk H)

private def step (h : l ≤ r) (L : ℝ) (hc : Continuous (Function.uncurry f)) (x₀ : E)
    (u : C(Icc l r, E)) : C(Icc l r, E) :=
  ⟨fun t => Real.exp (-(L*t.val)) • (x₀ + ∫ s in l..t.val, f s (actual h L u s)), by
    have H := intervalIntegral.continuous_primitive (μ := volume)
      (integrand h L hc u).intervalIntegrable l
    exact (continuous_const.mul continuous_subtype_val).neg.rexp.smul
      (continuous_const.add (H.comp continuous_subtype_val))⟩

private theorem contraction (h : l ≤ r) (L : ℝ) (hL : 0 ≤ L)
    (hc : Continuous (Function.uncurry f)) (x₀ : E)
    (hb : ∀ t ∈ Icc l r, ∀ x y, dist (f t x) (f t y) ≤ (L/2)*dist x y) :
    ContractingWith (1/2) (step h L hc x₀) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  let d := dist u v
  let Q : ℝ → ℝ := fun s => Real.exp (L*s) * (d/2)
  let q : ℝ → ℝ := fun s => (L/2) * (Real.exp (L*s) * d)
  have cq : Continuous q := by unfold q; fun_prop
  have dq (s : ℝ) : HasDerivAt Q (q s) s := by
    refine ((((hasDerivAt_id' s).const_mul L).exp).mul_const (d/2)).congr_deriv ?_
    unfold q
    ring
  have hi : ‖∫ s in l..t.val, f s (actual h L u s) - f s (actual h L v s)‖ ≤ Q t.val := by
    have hq : (∫ s in l..t.val, q s) = Q t.val - Q l :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dq s)
        (cq.intervalIntegrable _ _)
    have hpos : 0 ≤ Q l := by unfold Q d; positivity
    apply le_trans _ (show (∫ s in l..t.val, q s) ≤ Q t.val by rw [hq]; exact sub_le_self _ hpos)
    refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (Filter.Eventually.of_forall ?_) (cq.intervalIntegrable _ _)
    intro s hs
    rw [← dist_eq_norm]
    refine (hb s ⟨hs.1.le, hs.2.trans t.2.2⟩ _ _).trans ?_
    unfold q actual
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ContinuousMap.dist_apply_le_dist _) (Real.exp_pos _).le) (by positivity)
  rw [intervalIntegral.integral_sub ((integrand h L hc u).intervalIntegrable _ _)
    ((integrand h L hc v).intervalIntegrable _ _)] at hi
  simp only [step, ContinuousMap.coe_mk, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le)
  unfold Q d
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, dist_eq_norm]
  exact le_of_eq (by ring)

/-- Continuous globally Lipschitz fields admit a solution throughout the chosen window. -/
theorem solve [CompleteSpace E] (h : l ≤ r) (L : ℝ) (hL : 0 ≤ L)
    (hc : Continuous (Function.uncurry f)) (x₀ : E)
    (hb : ∀ t ∈ Icc l r, ∀ x y, dist (f t x) (f t y) ≤ (L/2)*dist x y) :
    ∃ z, z l = x₀ ∧ ∀ t ∈ Icc l r, HasDerivWithinAt z (f t (z t)) (Icc l r) t := by
  have hf := contraction h L hL hc x₀ hb
  let u := ContractingWith.fixedPoint _ hf
  let z := actual h L u
  have he (t : ℝ) (ht : t ∈ Icc l r) : z t = x₀ + ∫ s in l..t, f s (z s) := by
    have hh : step h L hc x₀ u = u := hf.fixedPoint_isFixedPt
    have ev := congrArg (fun w : C(Icc l r, E) => w ⟨t,ht⟩) hh
    change Real.exp (-(L*t)) • (x₀ + ∫ s in l..t, f s (z s)) = u ⟨t,ht⟩ at ev
    change Real.exp (L*t) • u (projIcc l r h t) = _
    rw [projIcc_of_mem h ht, ← ev, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
  refine ⟨z, by simpa using he l (left_mem_Icc.mpr h), ?_⟩
  intro t ht
  have H := integrand h L hc u
  have hd := intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable l t)
    H.aestronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt
  exact (hd.const_add x₀).hasDerivWithinAt.congr he (he t ht)

end
end Chain.Window
