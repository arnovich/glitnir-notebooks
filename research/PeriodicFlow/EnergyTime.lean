import PeriodicFlow.Classical
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Integrate the time derivative of the squared velocity difference on
a compact period cell and remove the growth coefficient by an integrating factor. -/

noncomputable section
namespace PeriodicFlow
open Set Filter MeasureTheory
open scoped Topology

def energy (u v : ℝ → Wind) (b : Place) (t : ℝ) : ℝ :=
  ∫ x in cell b, ‖u t x - v t x‖ ^ 2

variable {T : ℝ} {u v : ℝ → Wind} {p q : ℝ → Scalar}

private theorem slice_integrable (hu : ClassicalFlow T u p) (hv : ClassicalFlow T v q)
    (b : Place) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    IntegrableOn (fun x => ‖u s x - v s x‖ ^ 2) (cell b) := by
  have hc := (hu.space s hs).smooth.continuous.sub (hv.space s hs).smooth.continuous
  exact (hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

set_option maxHeartbeats 500000 in
theorem energy_continuous (hu : ClassicalFlow T u p) (hv : ClassicalFlow T v q)
    (b : Place) : ContinuousOn (energy u v b) (Icc 0 T) := by
  have hc : ContinuousOn (fun z : ℝ × Place => ‖u z.1 z.2 - v z.1 z.2‖ ^ 2)
      (Icc (0 : ℝ) T ×ˢ univ) := (hu.cont.sub hv.cont).norm.pow 2
  have compact : IsCompact (cell b) := isCompact_Icc
  obtain ⟨C, bound⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn
    (hc.mono (prod_mono (Subset.refl _) (subset_univ _)))
  refine continuousOn_of_dominated (μ := volume.restrict (cell b))
    (F := fun t x => ‖u t x - v t x‖ ^ 2) (bound := fun _ => C)
    (fun s hs => (slice_integrable hu hv b s hs).aestronglyMeasurable) ?_
    (integrableOn_const compact.measure_lt_top.ne) ?_
  · intro s hs
    filter_upwards [ae_restrict_mem compact.measurableSet] with x hx
    exact bound (s,x) ⟨hs,hx⟩
  · apply ae_of_all
    intro x
    have hmap : MapsTo (fun s : ℝ => (s,x)) (Icc 0 T) (Icc 0 T ×ˢ univ) :=
      fun _ hs => ⟨hs, mem_univ _⟩
    exact hc.comp' (f := fun s : ℝ => (s,x)) (by fun_prop) hmap

set_option maxHeartbeats 600000 in
theorem energy_derivative (hu : ClassicalFlow T u p) (hv : ClassicalFlow T v q)
    (b : Place) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (energy u v b)
      (∫ x in cell b, 2 * inner ℝ (u t x - v t x)
        (rhs (u t) (p t) x - rhs (v t) (q t) x)) t := by
  let src := fun s x => 2 * inner ℝ (u s x - v s x) (rhs (u s) (p s) x - rhs (v s) (q s) x)
  have cw := (hu.cont.sub hv.cont).mono
    (prod_mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := T)) (Subset.refl _))
  have hc : ContinuousOn (fun z : ℝ × Place => src z.1 z.2) (Ioo (0 : ℝ) T ×ˢ univ) :=
    (continuousOn_const (c := (2 : ℝ))).mul (cw.inner (𝕜 := ℝ) (hu.source.sub hv.source))
  have hmap : MapsTo (fun x : Place => (t,x)) (cell b) (Ioo 0 T ×ˢ univ) :=
    fun _ _ => ⟨ht, mem_univ _⟩
  have cx : ContinuousOn (src t) (cell b) :=
    hc.comp' (f := fun x : Place => (t,x)) (by fun_prop) hmap
  obtain ⟨l, r, _, nh, sub⟩ := exists_Icc_mem_subset_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have compact : IsCompact (cell b) := isCompact_Icc
  obtain ⟨C, bound⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn
    (hc.mono (prod_mono sub (subset_univ _)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => ‖u s x - v s x‖ ^ 2) (F' := src)
    (μ := volume.restrict (cell b)) (bound := fun _ => C) nh ?_
    (slice_integrable hu hv b t (Ioo_subset_Icc_self ht))
    (cx.aestronglyMeasurable compact.measurableSet) ?_
    (integrableOn_const compact.measure_lt_top.ne) ?_).2
  · filter_upwards [nh] with s hs
    exact (slice_integrable hu hv b s (Ioo_subset_Icc_self (sub hs))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem compact.measurableSet] with x hx
    exact fun s hs => bound (s,x) ⟨hs,hx⟩
  · exact ae_of_all _ fun x s hs => ((hu.dt s (sub hs) x).sub (hv.dt s (sub hs) x)).norm_sq

theorem energy_bound (hu : ClassicalFlow T u p) (hv : ClassicalFlow T v q)
    (b : Place) (he : u 0 = v 0) (M : ℝ)
    (cost : ∀ t ∈ Ioo (0 : ℝ) T,
      (∫ x in cell b, 2 * inner ℝ (u t x - v t x)
        (rhs (u t) (p t) x - rhs (v t) (q t) x)) ≤ (6*M^2) * energy u v b t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : energy u v b t ≤ 0 := by
  let C := 6 * M ^ 2
  let f := fun s => Real.exp (-C * s) * energy u v b s
  have cont : ContinuousOn f (Icc 0 T) :=
    (show ContinuousOn (fun s => Real.exp (-C * s)) (Icc 0 T) by fun_prop).mul
      (energy_continuous hu hv b)
  have dec : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont
    · rw [interior_Icc]
      exact fun s hs => ((((hasDerivAt_id' s).const_mul (-C)).exp).mul
        (energy_derivative hu hv b s hs)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    have d := (((hasDerivAt_id' s).const_mul (-C)).exp).mul (energy_derivative hu hv b s hs)
    change deriv ((fun x => Real.exp (-C * x)) * energy u v b) s ≤ 0
    rw [d.deriv]
    have h := mul_le_mul_of_nonneg_left (cost s hs) (Real.exp_pos (-C * s)).le
    unfold C at *
    linarith only [h]
  have zero : f 0 = 0 := by simp [f, energy, he]
  have h := (dec (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans_eq zero
  exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)

end PeriodicFlow
