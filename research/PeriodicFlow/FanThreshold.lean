import PeriodicFlow.FanCrowding
import PeriodicFlow.FanTransfer

/-! A scale-dependent efficiency threshold. The taper may be chosen
separately for every pair, with no restriction on the number of bands. -/
noncomputable section
namespace PeriodicFlow
open Set

def fanTight (η : ℝ) (V : Spectrum) (k q : RefGrid) : Prop :=
  ∃ K : ℝ, 63/64 < triadEfficiency K V k q ∧
    (64 * (1 - triadEfficiency K V k q))^5 * frequency q ^ 2 ≤ η^2

theorem fan_short_of_tight (geometry : TriadComparableRule) {V : Spectrum} (phys : PhysicalData V)
    {η : ℝ} (he : 0 ≤ η) {k q : RefGrid} (h : fanTight η V k q) : fanShort η k q := by
  obtain ⟨K,near,small⟩ := h
  exact le_of_not_gt fun big => (fan_efficiency geometry phys K k q he big near).not_ge small

/-- A positive, data-dependent choice avoiding division by zero for the zero field. -/
def fanRadius (Z : Spectrum) (c : ℝ) : ℝ := c^2 / (108*(1+mass Z^2))

theorem fan_radius_pos (Z : Spectrum) {c : ℝ} (hc : 0 < c) : 0 < fanRadius Z c := by
  unfold fanRadius
  positivity

theorem fan_radius_cap (Z : Spectrum) (c : ℝ) : 4*(27*fanRadius Z c)*mass Z^2 ≤ c^2 := by
  unfold fanRadius
  field_simp
  nlinarith [sq_nonneg c]

/-- Every outward pair meeting the threshold can be counted at once,
even if it does not cross the far cut. The estimate uses absolute work. -/
theorem fan_tight_rate (geometry : TriadComparableRule) (absorb : FanAbsorbRule)
    {n : ℕ} {Z : Spectrum} {u f : ℝ → Spectrum} {T t c : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (hc : 0 < c) :
    let V := velocity frequency (u t)
    fanAbs (2^n) (fun k q => frequency q ≤ frequency k ∧ fanTight (fanRadius Z c) V k q) V ≤
      c * residenceViscosity (2^n) u t := by
  have he := fan_radius_pos Z hc
  have phys := cut.physical data (by positivity) t ht
  exact fan_trim absorb cut data ht (by positivity) hc.le (fan_radius_cap Z c) _
    (fun _ _ h => h.1) (fan_ball he.le _ _
      (fun _ _ h => fan_short_of_tight geometry phys he.le h.2))

end PeriodicFlow
