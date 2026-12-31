import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LipidTiming.Motion

/-! # A common instantaneous source

Both classes use the same source z(t). Different clocks allow
different arrival times. Their endpoints agree on the attenuation
of the previous composition. We compare the normalized inflow
densities, not the instantaneous rate coefficients.
-/

namespace LipidTiming
noncomputable section

open Set

variable {ι : Type*} [Fintype ι] {r D k : ℝ} {a b : ι → ℝ} {x y : Row ι}

/-- A composition trajectory with the actual differential equation. -/
structure Course (p : Clock r) (z : ℝ → ι → ℝ) (x y : ι → ℝ) where
  state : ℝ → ι → ℝ
  start : state 0 = x
  stop : state 1 = y
  pool : ∀ t ∈ unit, Pool (state t)
  continuous : ∀ i, ContinuousOn (fun t => state t i) unit
  law : ∀ t ∈ middle, ∀ i,
    HasDerivAt (fun u => state u i) (p.rate t * (z t i - state t i)) t

/-- Two continuous rates with a common integrated rate and a single
instantaneous input. The source and both rates can change at the
boundaries between sample intervals. -/
structure Gap (r : ℝ) (x y : Row ι) where
  z : ℝ → ι → ℝ
  source : ∀ t ∈ unit, Pool (z t)
  continuous : ∀ i, ContinuousOn (fun t => z t i) unit
  pe : Clock r
  pg : Clock r
  first : Course pe z x.pe y.pe
  second : Course pg z x.pg y.pg

def Gap.Skew (g : Gap r x y) (D : ℝ) : Prop :=
  ∀ t ∈ unit, g.pe.f t ≤ D * g.pg.f t ∧ g.pg.f t ≤ D * g.pe.f t

def Gap.Range (g : Gap r x y) (H : ℝ) : Prop :=
  ∀ i, ∃ l : ℝ, 0 ≤ l ∧ ∀ t ∈ unit, l ≤ g.z t i ∧ g.z t i ≤ H * l

def Gap.Active (g : Gap r x y) : Prop :=
  ∀ t ∈ unit, 0 < g.pe.rate t ∧ 0 < g.pg.rate t ∧ Inside (g.z t)

/-- Exact integral identity, derived from the differential equation. -/
theorem Course.incoming {z : ℝ → ι → ℝ} {a b : ι → ℝ} {p : Clock r}
    (c : Course p z a b) (i : ι) (h : ContinuousOn (fun t => z t i) unit) :
    (∫ t in (0 : ℝ)..1, p.f t * z t i) = b i - r * a i := by
  have der (t : ℝ) (ht : t ∈ middle) :
      HasDerivAt (fun u => p.w u * c.state u i) (p.f t * z t i) t := by
    have ne := (p.pos t (Ioo_subset_Icc_self ht)).ne'
    convert (p.derivative t ht).mul (c.law t ht i) using 1
    unfold Clock.rate
    field_simp
    ring
  have raw := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (p.continuous.mul (c.continuous i)) der
    ((p.smooth.mul h).intervalIntegrable_of_Icc zero_le_one)
  simpa only [Pi.mul_apply, c.start, c.stop, p.start, p.stop, one_mul] using raw

end
end LipidTiming
