import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import OrbitLoss.Model

/-! Every admissible angular control defines a unique trajectory on the
given interval. This is a linear existence statement without requiring a
positive inverse radius. The physical realizations are checked separately. -/

noncomputable section
namespace OrbitLoss
open Set MeasureTheory Real

variable {W K T : ℝ} {θ v q y p : ℝ → ℝ}

/-- The increment hypothesis alone supplies continuity for the angular clock. -/
theorem Capped.continuous (d : Capped W K id q) (hK : 0 ≤ K) :
    ContinuousOn q (Icc 0 W) := by
  have hh {s t : ℝ} (hs : s ∈ Icc 0 W) (ht : t ∈ Icc 0 W) (hst : s ≤ t) :
      dist (q t) (q s) ≤ K * dist t s := by
    obtain ⟨hl,hu⟩ := d.change hs.1 hst ht.2
    rw [Real.dist_eq, abs_of_nonneg hl, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hu
  apply LipschitzOnWith.continuousOn (K := ⟨K,hK⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total s t with h|h
  · rw [dist_comm, dist_comm s t]
    exact hh hs ht h
  exact hh ht hs h

/-- Extend a function on a closed window by holding the endpoint values. -/
def held (h : 0 ≤ W) (q : ℝ → ℝ) (s : ℝ) := q (projIcc 0 W h s)

lemma held_cont (h : 0 ≤ W) (hq : ContinuousOn q (Icc 0 W)) : Continuous (held h q) :=
  (continuousOn_iff_continuous_domRestrict.mp hq).comp continuous_projIcc

lemma held_eq (h : 0 ≤ W) (q : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc 0 W) : held h q s = q s := by
  simp [held, projIcc_of_mem h hs]

lemma primitive {f : ℝ → ℝ} (h : Continuous f) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- Integrating in a rotating frame gives the solution directly. -/
theorem Capped.exists_motion (d : Capped W K id q) (hW : 0 ≤ W) (hK : 0 ≤ K) :
    ∃ y p, Motion W (fun _ => 1) q y p := by
  let r := held hW q
  have hr : Continuous r := held_cont hW (d.continuous hK)
  let A := fun u => ∫ s in (0:ℝ)..u, r s * cos s
  let B := fun u => ∫ s in (0:ℝ)..u, r s * sin s
  have ha (t : ℝ) : HasDerivAt A (r t * cos t) t := primitive (hr.mul continuous_cos) t
  have hb (t : ℝ) : HasDerivAt B (r t * sin t) t := primitive (hr.mul continuous_sin) t
  let Y := fun t => B t * cos t - A t * sin t
  let P := fun t => A t * cos t + B t * sin t
  have hy (t : ℝ) : HasDerivAt Y (-1 * P t) t := by
    convert ((hb t).mul (hasDerivAt_cos t)).sub ((ha t).mul (hasDerivAt_sin t)) using 1
    dsimp [P]
    ring
  have hp (t : ℝ) : HasDerivAt P (1 * (Y t + r t)) t := by
    convert ((ha t).mul (hasDerivAt_cos t)).add ((hb t).mul (hasDerivAt_sin t)) using 1
    dsimp [Y]
    linear_combination -r t * sin_sq_add_cos_sq t
  refine ⟨Y, P, fun t _ => (hy t).continuousAt.continuousWithinAt,
    fun t _ => (hp t).continuousAt.continuousWithinAt, by simp [Y,A,B], by simp [P,A,B],
    fun t _ => hy t, ?_⟩
  intro t ht
  simpa only [r, held_eq hW q (Ioo_subset_Icc_self ht)] using hp t

/-- A difference of solutions rotates without changing its squared norm. -/
theorem Motion.unique {z u : ℝ → ℝ} (m : Motion T v q y p) (n : Motion T v q z u) :
    EqOn y z (Icc 0 T) ∧ EqOn p u (Icc 0 T) := by
  let G := fun s => -((y s - z s)^2 + (p s - u s)^2)
  have hc : ContinuousOn G (Icc 0 T) := (((m.cy.sub n.cy).pow 2).add ((m.cp.sub n.cp).pow 2)).neg
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt G 0 s := by
    convert ((((m.dy s hs).sub (n.dy s hs)).pow 2).add
      (((m.dp s hs).sub (n.dp s hs)).pow 2)).neg using 1
    norm_num
    ring
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) : y s = z s ∧ p s = u s := by
    have le := rising (g := fun _ => 0) hc hd (fun _ _ => le_rfl)
      (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1
    simp [G,m.y0,m.p0,n.y0,n.p0] at le
    constructor <;> nlinarith [sq_nonneg (y s - z s),sq_nonneg (p s - u s)]
  exact ⟨fun s hs => (bound s hs).1,fun s hs => (bound s hs).2⟩

end OrbitLoss
