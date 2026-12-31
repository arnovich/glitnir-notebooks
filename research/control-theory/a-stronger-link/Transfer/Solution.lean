import Transfer.Window
import Mathlib.Tactic.FinCases

/-! # Existence and contraction in the physical amplitudes -/
namespace Chain
open Set
noncomputable section

variable {l r g K : ℝ} {p s : ℝ → ℝ} {z w : Amplitudes}

private abbrev Vector := Fin 4 → ℝ

private def vectorField (g K : ℝ) (p s : ℝ → ℝ) (t : ℝ) (v : Vector) : Vector :=
  ![-(p t * v 1), p t * v 0 - g * v 1 - K * v 2, K * v 1 - g * v 2 - s t * v 3,
    s t * v 2]

private theorem linear_bound (g K : ℝ) (l r : ℝ) (hp : Continuous p) (hs : Continuous s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc l r, ∀ x y, dist (vectorField g K p s t x)
      (vectorField g K p s t y) ≤ (L/2) * dist x y := by
  obtain ⟨P,hP⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hp.continuousOn
  obtain ⟨S,hS⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hs.continuousOn
  refine ⟨2*(|P|+|S|+|g|+|K|), by positivity, ?_⟩
  intro t ht x y
  have line (c B : ℝ) (hc : |c| ≤ |B|) (i : Fin 4) :
      dist (c*x i) (c*y i) ≤ |B| * dist x y := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
    exact mul_le_mul hc (dist_le_pi_dist x y i) dist_nonneg (abs_nonneg _)
  have lp := line (p t) P ((hP t ht).trans (le_abs_self P))
  have ls := line (s t) S ((hS t ht).trans (le_abs_self S))
  have lg := line g g le_rfl
  have lk := line K K le_rfl
  rw [dist_pi_le_iff (by positivity)]
  have pn : 0 ≤ |P| * dist x y := by positivity
  have sn : 0 ≤ |S| * dist x y := by positivity
  have gn : 0 ≤ |g| * dist x y := by positivity
  have kn : 0 ≤ |K| * dist x y := by positivity
  intro i
  fin_cases i
  · change dist (-(p t * x 1)) (-(p t * y 1)) ≤ _
    rw [dist_neg_neg]
    linarith only [lp 1,sn,gn,kn]
  · change dist (p t*x 0-g*x 1-K*x 2) (p t*y 0-g*y 1-K*y 2) ≤ _
    apply (dist_sub_sub_le _ _ _ _).trans
    apply (add_le_add (dist_sub_sub_le _ _ _ _) le_rfl).trans
    linarith only [lp 0,lg 1,lk 2,sn]
  · change dist (K*x 1-g*x 2-s t*x 3) (K*y 1-g*y 2-s t*y 3) ≤ _
    apply (dist_sub_sub_le _ _ _ _).trans
    apply (add_le_add (dist_sub_sub_le _ _ _ _) le_rfl).trans
    linarith only [lk 1,lg 2,ls 3,pn]
  · change dist (s t*x 2) (s t*y 2) ≤ _
    linarith only [ls 2,pn,gn,kn]

theorem exists_motion (hlr : l ≤ r) (g K : ℝ) (hp : Continuous p) (hs : Continuous s) :
    ∃ z, Prepared z l ∧ Motion g K p s l r z := by
  obtain ⟨L,hL,hb⟩ := linear_bound g K l r hp hs
  have hc : Continuous (Function.uncurry (vectorField g K p s)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Function.uncurry, vectorField] <;> fun_prop
  obtain ⟨v,h0,hv⟩ := Window.solve hlr L hL hc ![1,0,0,0] hb
  refine ⟨⟨fun t => v t 0, fun t => v t 1, fun t => v t 2, fun t => v t 3⟩, ?_, ?_⟩
  · simp [Prepared,h0]
  · exact ⟨fun t ht => hasDerivWithinAt_pi.mp (hv t ht) 0,
      fun t ht => hasDerivWithinAt_pi.mp (hv t ht) 1,
      fun t ht => hasDerivWithinAt_pi.mp (hv t ht) 2,
      fun t ht => hasDerivWithinAt_pi.mp (hv t ht) 3⟩

end
end Chain
