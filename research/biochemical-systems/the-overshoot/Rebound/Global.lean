import Mathlib
import MathlibExt.Analysis.ODE.MaximalSolution
import Rebound.Barrier

/-! Solutions for all `t ≥ 0` of a locally Lipschitz field with at most linear outward growth. -/

namespace Rebound
open Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem lipschitz_ball {Φ : E → E} (h : LocallyLipschitz Φ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K Φ (closedBall 0 R) :=
  h.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)

theorem exists_solution {Φ : E → E} (hΦ : LocallyLipschitz Φ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ p, ⟪p, Φ p⟫ ≤ C * (1 + ‖p‖ ^ 2)) (p₀ : E) :
    ∃ p : ℝ → E, p 0 = p₀ ∧ ∀ t ≥ 0, HasDerivWithinAt p (Φ (p t)) (Ici 0) t := by
  obtain ⟨I, p, h0, hI, h0I, hord, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      (univ : Set (ℝ × E)) (fun q => Φ q.2) 0 p₀ isOpen_univ (mem_univ _)
      (hΦ.continuous.comp continuous_snd).continuousOn (by
        rintro ⟨t₀, q⟩ -
        obtain ⟨K, s, hs, hK⟩ := hΦ q
        refine ⟨K, univ ×ˢ s, prod_mem_nhds univ_mem hs, ?_⟩
        rintro t x y ⟨⟨-, h1⟩, -⟩ ⟨⟨-, h2⟩, -⟩
        exact hK.dist_le_mul _ h1 _ h2)
  have hall : Ici (0 : ℝ) ⊆ I := by
    intro T hT
    by_contra hTI
    have hlt : ∀ t ∈ I, t < T := fun t ht => by
      by_contra h
      exact hTI (hord 0 h0I t ht ⟨hT, not_lt.mp h⟩)
    let B := (1 + ‖p₀‖ ^ 2) * Real.exp (2 * C * T)
    obtain ⟨⟨c, hcI, hc⟩, -⟩ := hexit (Icc 0 T ×ˢ closedBall 0 B)
      (isCompact_Icc.prod (isCompact_closedBall 0 B)) (subset_univ _)
    let s := max c 0
    have hsI : s ∈ I := by
      rcases max_choice c 0 with h | h <;> simp only [s, h] <;> assumption
    have hs0 : 0 ≤ s := le_max_right _ _
    have hsub : Icc 0 s ⊆ I := hord 0 h0I s hsI
    refine hc s hsI (le_max_left _ _) ⟨⟨hs0, (hlt s hsI).le⟩, ?_⟩
    have cont : ContinuousOn p (Icc 0 s) :=
      fun t ht => (hsol t (hsub ht)).2.continuousAt.continuousWithinAt
    have := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => 1 + ‖p t‖ ^ 2)
      (f' := fun t => 2 * ⟪p t, Φ (p t)⟫) (δ := 1 + ‖p 0‖ ^ 2) (K := 2 * C) (ε := 0)
      (a := 0) (b := s) (continuousOn_const.add (cont.norm.pow 2))
      (fun u hu r hr => (((hsol u (hsub ⟨hu.1, hu.2.le⟩)).2.hasDerivWithinAt (s := Ici u)).norm_sq.const_add
        1).liminf_right_slope_le hr)
      le_rfl (fun u _ => by linarith [hg (p u)]) s ⟨hs0, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero] at this
    rw [mem_closedBall_zero_iff]
    have h2 : (1 + ‖p 0‖ ^ 2) * Real.exp (2 * C * s) ≤ B := by
      rw [h0]; simp only [B]; gcongr; exact (hlt s hsI).le
    nlinarith [sq_nonneg (‖p s‖ - 1)]
  exact ⟨p, h0, fun t ht => (hsol t (hall ht)).2.hasDerivWithinAt⟩

/-- Two solutions on `[0, T]` from one start agree there. -/
theorem solution_unique {Φ : E → E} (hΦ : LocallyLipschitz Φ) {T : ℝ} {p q : ℝ → E}
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (Φ (p t)) (Ici 0) t)
    (hq : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (Φ (q t)) (Ici 0) t) (h0 : p 0 = q 0) :
    EqOn p q (Icc 0 T) := by
  have sub : Icc (0 : ℝ) T ⊆ Ici 0 := Icc_subset_Ici_self
  have cp : ContinuousOn p (Icc 0 T) := fun t ht => (hp t ht).continuousWithinAt.mono sub
  have cq : ContinuousOn q (Icc 0 T) := fun t ht => (hq t ht).continuousWithinAt.mono sub
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cq
  obtain ⟨K, hK⟩ := lipschitz_ball hΦ (max B C)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => Φ)
    (s := fun _ => closedBall 0 (max B C)) (K := K) (fun _ _ => hK)
    cp (fun t ht => (hp t ⟨ht.1, ht.2.le⟩).mono (Ici_subset_Ici.mpr ht.1)) (fun t ht => ?_)
    cq (fun t ht => (hq t ⟨ht.1, ht.2.le⟩).mono (Ici_subset_Ici.mpr ht.1)) (fun t ht => ?_) h0
  · exact mem_closedBall_zero_iff.mpr ((hB t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _))
  · exact mem_closedBall_zero_iff.mpr ((hC t ⟨ht.1, ht.2.le⟩).trans (le_max_right _ _))

/-- A function that does not fall while it is negative stays nonnegative. -/
theorem Moves.stays_nonneg {f f' : ℝ → ℝ} (h : Moves f f') (h0 : 0 ≤ f 0)
    (hb : ∀ t ≥ 0, f t ≤ 0 → 0 ≤ f' t) : ∀ t ≥ 0, 0 ≤ f t := by
  intro t ht
  have key (ε : ℝ) (hε : 0 < ε) : -(ε * (1 + t)) ≤ f t := by
    have m : Moves (fun s => f s + ε * (1 + s)) fun s => f' s + ε := fun s hs =>
      ((h s hs).add (((hasDerivWithinAt_id s _).const_add 1).const_mul ε)).congr_deriv (by simp)
    have := m.stays_above (m := 0) le_rfl (by simp; positivity) (fun s hs e => by
      have hs : 0 ≤ s := hs
      have : 0 ≤ ε * (1 + s) := by positivity
      linarith [hb s hs (by linarith)]) t ht
    linarith
  by_contra neg
  push Not at neg
  have pos : 0 < 1 + t := by linarith
  have := key (-f t / (2 * (1 + t))) (by apply div_pos <;> linarith)
  have e : -f t / (2 * (1 + t)) * (1 + t) = -f t / 2 := by field_simp
  linarith

end Rebound
