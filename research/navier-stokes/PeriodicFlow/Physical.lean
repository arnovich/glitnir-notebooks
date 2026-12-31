import PeriodicFlow.PressureField
import PeriodicFlow.TimeField
import PeriodicFlow.TransportField
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Classical momentum balance in physical space. We use the conservative form
of the convection term and recover the pressure with zero constant mode. -/
noncomputable section
namespace PeriodicFlow
open Set Filter Topology

abbrev Place := Fin 3 → ℝ
def flowField (u : ℝ → Spectrum) (s : ℝ) := field (velocity frequency (u s))
def flowPressure (u : ℝ → Spectrum) (s : ℝ) := pressure (velocity frequency (u s))
def convection (v : Place → RefSpace) (x : Place) : RefSpace :=
  ∑ j : Fin 3, deriv (fun s : ℝ => v (x + s • Pi.single j 1) j •
    v (x + s • Pi.single j 1)) 0

theorem physical_rhs {a : Spectrum} (ha : Rapid frequency a) (x : Place) :
    field (acceleration a) x = laplaceField (field a) x - convection (field a) x -
      gradField (pressure a) x := by
  rw [laplace_field ha, convection, ← transport_field ha, pressure_gradient ha]
  have lap : Rapid frequency (fun k => (frequency k ^ 2) • a k) := by
    intro j
    simpa only [norm_smul, Real.norm_of_nonneg (sq_nonneg _), pow_add, mul_assoc]
      using ha (j + 2)
  have he := (((rapid_field_sum lap x).neg.sub (rapid_field_sum (transport_rapid ha) x)).sub
    (rapid_field_sum (pressure_gradient_rapid ha) x))
  rw [← he.tsum_eq]
  apply tsum_congr
  intro k
  have eq := pressure_identity ha k
  simp only [acceleration, Pi.sub_apply]
  rw [show velocity frequency (flux refDirection a) k =
    -((Complex.I * pressureMode a k) • refVector k) - transport a k by
      exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left eq)]
  simp only [smul_sub, smul_neg]
  abel

variable {A w : Spectrum} {u : ℝ → Spectrum}

theorem pointwise_equation (h : ClassFlow A w u) (t : ℝ) (ht : 0 ≤ t) (x : Place) :
    HasDerivWithinAt (fun s => flowField u s x)
      (laplaceField (flowField u t) x - convection (flowField u t) x -
        gradField (flowPressure u t) x) (Ici 0) t := by
  unfold flowField flowPressure
  rw [← physical_rhs (h.physical t ht).rapid]
  rcases ht.eq_or_lt with rfl | hpos
  · have he := (h.global.2.1 1 zero_le_one).evolution ref_direction_unit frequency_nonneg
      ref_length_add
    have hc := field_continuous he.vel x
    have hd := field_continuous (he.velFlux.sub he.velLap) x
    have sub : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := Ioo (0 : ℝ) 1) (fun s hs =>
        (time_field h.global hs.1 x).differentiableAt.differentiableWithinAt)
      ((hc 0 (left_mem_Icc.mpr zero_le_one)).mono sub)
      (Ioo_mem_nhdsGT zero_lt_one) ?_
    have lim := ((hd 0 (left_mem_Icc.mpr zero_le_one)).mono sub).tendsto
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (time_field h.global hs x).deriv.symm
  · exact (time_field h.global hpos x).hasDerivWithinAt

end PeriodicFlow
