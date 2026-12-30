import PeriodicFlow.Gauge
import PeriodicFlow.PhysicalUnique
import PeriodicFlow.PressureTime
import PeriodicFlow.Realization

/-! Classical global existence and velocity uniqueness for periodic flow.
The conclusion is stated entirely in spatial and time variables. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped ContDiff

/-- At every finite horizon the same real fields are smooth through both
endpoints, solve the physical equation and agree in velocity with every
classical competitor having this initial trace. -/
structure Eternal (start : Wind) (v : ℝ → Wind) (p : ℝ → Scalar) : Prop where
  trace : v 0 = start
  realVelocity : ∀ t : ℝ, 0 ≤ t → ∀ x j, (v t x j).im = 0
  realPressure : ∀ t : ℝ, 0 ≤ t → ∀ x, (p t x).im = 0
  zeroMean : ∀ t : ℝ, 0 ≤ t → ∀ b : Place, (∫ x in cell b, v t x) = 0
  gauge : ∀ t : ℝ, 0 ≤ t → ∀ b : Place, (∫ x in cell b, p t x) = 0
  smoothVelocity : ∀ T : ℝ, 0 < T →
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => v z.1 z.2) (Icc 0 T ×ˢ univ)
  smoothPressure : ∀ T : ℝ, 0 < T →
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => p z.1 z.2) (Icc 0 T ×ˢ univ)
  solves : ∀ T : ℝ, 0 ≤ T → ClassicalFlow T v p
  momentum : ∀ t : ℝ, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => v s x)
    (laplaceField (v t) x - convection (v t) x - gradField (p t) x) (Ici 0) t
  unique : ∀ (T : ℝ) (z : ℝ → Wind) (q : ℝ → Scalar),
    ClassicalFlow T z q → z 0 = start → EqOn v z (Icc 0 T)

def NoBlowup (start : Wind) : Prop := ∃ v p, Eternal start v p

theorem smooth_velocity_slab {A w : Spectrum} {u : ℝ → Spectrum} (h : ClassFlow A w u)
    (T : ℝ) (ht : 0 < T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => field (velocity frequency (u z.1)) z.2)
      (Icc 0 T ×ˢ univ) :=
  joint_closed (a := fun s => velocity frequency (u s))
    (temporal_smooth (h.global.2.1 T ht.le)) ht

theorem smooth_pressure_slab {A w : Spectrum} {u : ℝ → Spectrum} (h : ClassFlow A w u)
    (T : ℝ) (ht : 0 < T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => pressure (velocity frequency (u z.1)) z.2)
      (Icc 0 T ×ˢ univ) :=
  pressure_closed (a := fun s => velocity frequency (u s))
    (temporal_smooth (h.global.2.1 T ht.le)) ht

/-- Reuse the physical realization and uniqueness argument for any reference
whose normalized evolution and initial trace have been established. -/
theorem realize_flow {A w : Spectrum} {u : ℝ → Spectrum} {start : Wind}
    (hu : ClassFlow A w u) (trace : flowField u 0 = start) : NoBlowup start := by
  refine ⟨flowField u, flowPressure u, trace, ?_, ?_, ?_, ?_, ?_, ?_, classical_reconstruction hu,
    pointwise_equation hu, ?_⟩
  · intro t ht y j
    have hdata := hu.physical t ht
    exact real_synthesis _ hdata.real
      (by simpa only [pow_zero, one_mul] using hdata.rapid 0) y j
  · intro t ht y
    exact pressure_real (hu.physical t ht).rapid (hu.physical t ht).real y
  · intro t ht b
    exact field_integral (hu.physical t ht).rapid (hu.physical t ht).mean b
  · intro t ht b
    exact pressure_integral (hu.physical t ht).rapid b
  · exact smooth_velocity_slab hu
  · exact smooth_pressure_slab hu
  · intro T z q hz h0 t ht
    exact physical_unique (classical_reconstruction hu T (ht.1.trans ht.2)) hz
      (trace.trans h0.symm) ht

end PeriodicFlow
