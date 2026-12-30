import MissingBit.Comparison
import MissingBit.Picard
import MissingBit.Regularity

/-! # Constructing solutions

The clipped field is globally Lipschitz in the state. At a negative
coordinate the corresponding clipped value is zero and its rate is
nonnegative. The sum S + X can only decrease. Together with the upper
bounds on production and demand these inequalities keep the trajectory
inside the box, so the clipping never changes its rates.
-/

namespace MissingBit
open MeasureTheory Set

variable {x : ℝ → State} {x₀ : State} {d : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

theorem IntegralSolution.transfer {F G : ℝ → State → State}
    (h : IntegralSolution F x₀ x) (eq : ∀ t ∈ horizon, F t (x t) = G t (x t)) :
    IntegralSolution G x₀ x := by
  refine ⟨h.cont, h.integrable.congr ?_, ?_⟩
  · intro t ht
    apply eq
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 25)] at ht
    exact Ioc_subset_Icc_self ht
  · intro t ht
    rw [h.eqn t ht]
    exact congrArg (x₀ + ·) (intervalIntegral.integral_congr
      (fun _ hs => eq _ (uIcc_subset_Icc start_mem ht hs)))

private theorem clip_zero {z : State} {i : Fin 4} (hi : z i < 0) : clip z i = 0 :=
  max_eq_left ((min_le_right _ _).trans hi.le)

private theorem clip_cap {z : State} {i : Fin 4} (hi : cap i < z i) : clip z i = cap i := by
  have hc : 0 ≤ cap i := (clip_physical z i).1.trans (clip_physical z i).2
  exact (congrArg (max (0 : ℝ)) (min_eq_left hi.le)).trans (max_eq_right hc)

private theorem initial_nonneg (hi : Initial x₀) (i : Fin 4) : 0 ≤ x₀ i := by
  fin_cases i <;> norm_num <;> linarith [hi.s.1, hi.biomass.1, hi.e.1, hi.m.1]

private theorem inward (p : Plant) (z : State) {v : ℝ} (hv : 0 ≤ v) (q : ℝ)
    (i : Fin 4) (h : z i < 0) : 0 ≤ field p q v (clip z) i := by
  have e := clip_zero h
  fin_cases i
  · change clip z 0 = 0 at e
    change 0 ≤ -growth p (clip z) * clip z 1
    simp [growth, e]
  · change clip z 1 = 0 at e
    change 0 ≤ (growth p (clip z) - p.loss) * clip z 1
    simp [e]
  · change clip z 2 = 0 at e
    change 0 ≤ v - (p.decay + growth p (clip z)) * clip z 2
    simpa [e] using hv
  · change clip z 3 = 0 at e
    change 0 ≤ p.a * clip z 2 - (p.b + growth p (clip z)) * clip z 3 - removal p q (clip z 3)
    simpa [removal, e] using
      mul_nonneg (by linarith [p.ha.1] : 0 ≤ p.a) (clip_physical z 2).1

private theorem clipped_physical (p : Plant) (hd : Demand d) (hu : Policy u) (hi : Initial x₀)
    (h : IntegralSolution (clipped p d u) x₀ x) : ∀ t ∈ horizon, Physical (x t) := by
  have nn (i : Fin 4) : ∀ t ∈ horizon, 0 ≤ x t i := by
    apply (h.coord i).nonneg
    · exact fun t ht => inward p (x t) (hu.bound t ht (clip (x t) 3)).1 (d t) i
    · rw [h.start]
      exact initial_nonneg hi i
  have total : ∀ t ∈ horizon, x t 0 + x t 1 ≤ 501 / 500 := by
    apply ((h.coord 0).add (h.coord 1)).le_const
    · intro t _ _
      let z := clip (x t)
      change -growth p z * z 1 + (growth p z - p.loss) * z 1 ≤ 0
      linarith [mul_nonneg p.hloss.1 (clip_physical (x t) 1).1]
    · rw [h.start]
      linarith [hi.s.2, hi.biomass.2]
  intro t ht i
  refine ⟨nn i t ht, ?_⟩
  fin_cases i
  · change x t 0 ≤ 101 / 100
    linarith [total t ht, nn 1 t ht]
  · change x t 1 ≤ 2
    linarith [total t ht, nn 0 t ht]
  · refine (h.coord 2).le_const (L := cap 2) ?_ ?_ t ht
    · intro s hs high
      let z := clip (x s)
      have e : z 2 = 2 := clip_cap high
      change u s (z 3) - (p.decay + growth p z) * z 2 ≤ 0
      rw [e]
      linarith [(hu.bound s hs (z 3)).2, p.hdecay.1, (growth_bounds p (clip_physical (x s))).1]
    · rw [h.start]
      change x₀ 2 ≤ 2
      linarith [hi.e.2]
  · refine (h.coord 3).le_const (L := cap 3) ?_ ?_ t ht
    · intro s hs high
      let z := clip (x s)
      have m : z 3 = 3 := clip_cap high
      have ez : z 2 ≤ 2 := (clip_physical (x s) 2).2
      change p.a * z 2 - (p.b + growth p z) * z 3 - removal p (d s) (z 3) ≤ 0
      rw [m]
      linarith [mul_le_mul_of_nonneg_right p.ha.2 (clip_physical (x s) 2).1,
        p.hb.1, (growth_bounds p (clip_physical (x s))).1,
        (removal_bounds p (hd.2 s hs) (by norm_num : (0 : ℝ) ≤ 3)).1]
    · rw [h.start]
      change x₀ 3 ≤ 3
      linarith [hi.m.2]

/-- Every admissible forcing has a solution of the original equations. -/
theorem plant_exists (p : Plant) (hd : Demand d) (hu : Policy u) (hi : Initial x₀) :
    ∃ x, IntegralSolution (rhs p d u) x₀ x ∧ ∀ t ∈ horizon, Physical (x t) := by
  obtain ⟨x, h⟩ := integral_exists (clipped p d u) (clipped_lipschitz p hd hu)
    (clipped_integrable p hd hu) x₀
  have hp := clipped_physical p hd hu hi h
  exact ⟨x, h.transfer (fun t ht => by rw [clipped, clip_eq (hp t ht)]), hp⟩

end MissingBit
