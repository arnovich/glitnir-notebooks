import PeriodicFlow.RatCaps
import PeriodicFlow.RatPair

/-! Translate finite rational velocity and convolution tables to the spectra
used by the full PDE. Normalization is performed only after projection. -/
namespace PeriodicFlow

abbrev QField := RefGrid → QVec

def qPair (S : Finset RefGrid) (u v : QField) : QField :=
  fun k => ∑ p ∈ S, ratPair k (u p) (v (k-p))

def qLap (u : QField) : QField := fun k => waveSq k • u k

structure QTable where
  keys : Finset RefGrid
  rows : QField

def QTable.val (A : QTable) : QField := fun k => if k ∈ A.keys then A.rows k else 0

theorem QTable.off (A : QTable) : ∀ k ∉ A.keys, A.val k = 0 :=
  fun _ hk => ite_eq_right hk

variable {S : Finset RefGrid} {u v : QField}

theorem q_pair_off (hv : ∀ k ∉ S, v k = 0) (u : QField) :
    ∀ k ∉ sumSupport S, qPair S u v k = 0 := by
  intro k hk
  apply Finset.sum_eq_zero
  intro p hp
  have miss : k - p ∉ S := by
    intro ht
    apply hk
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨(p,k-p), Finset.mem_product.mpr ⟨hp, ht⟩, add_sub_cancel _ _⟩))
  funext j
  simp [ratPair, hv _ miss, dotK]

noncomputable section

def qVel (u : QField) : Spectrum := fun k => oddVec (u k)

def qNorm (u : QField) := inverseWeight (qVel u)

private def oddMap : QVec →+ RefSpace where
  toFun := oddVec
  map_zero' := odd_zero
  map_add' := by
    intro v w
    apply PiLp.ext
    intro j
    simp [oddVec, mul_add]

theorem q_norm_add (a b : QField) : qNorm (a + b) = qNorm a + qNorm b := by
  funext k
  change (frequency k)⁻¹ • oddMap (a k + b k) = _
  rw [map_add, smul_add]
  rfl

theorem q_norm_sub (a b : QField) : qNorm (a - b) = qNorm a - qNorm b := by
  funext k
  change (frequency k)⁻¹ • oddMap (a k - b k) = _
  rw [map_sub, smul_sub]
  rfl

private theorem odd_scale (c : ℚ) (v : QVec) :
    oddVec (c • v) = (c:ℝ) • oddVec v := by
  apply PiLp.ext
  intro j
  simp [oddVec, Complex.real_smul]
  ring

theorem q_norm_scale (h : ℚ) (a : QField) :
    qNorm (h • a) = (h:ℝ) • qNorm a := by
  funext k
  simp only [qNorm, inverseWeight, qVel, Pi.smul_apply, odd_scale, smul_comm ((frequency k)⁻¹)]

theorem q_lap (a : QField) : supportLap (qNorm a) = qNorm (qLap a) := by
  funext k
  simp only [supportLap, qNorm, inverseWeight, qVel, qLap, odd_scale, wave_sq,
    smul_comm ((frequency k)⁻¹)]

theorem q_off (hu : ∀ k ∉ S, u k = 0) : ∀ k ∉ S, qNorm u k = 0 := by
  intro k hk
  simp [qNorm, inverseWeight, qVel, hu k hk]

theorem q_velocity (hz : u 0 = 0) : velocity frequency (qNorm u) = qVel u := by
  funext k
  by_cases hk : k = 0
  · simp [qNorm, velocity, qVel, hk, hz, inverseWeight]
  rw [velocity, qNorm, inverseWeight, frequency, smul_inv_smul₀ (mt (ref_length_zero _).mp hk)]

theorem q_pair (hu : ∀ k ∉ S, u k = 0) (v : QField) :
    (-Complex.I) • bilinear refDirection (qVel u) (qVel v) = qNorm (qPair S u v) := by
  funext k
  rw [Pi.smul_apply, bilinear, tsum_eq_sum (s := S)]
  · rw [Finset.smul_sum]
    change _ = (frequency k)⁻¹ • oddMap (∑ p ∈ S, ratPair k (u p) (v (k-p)))
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => rat_pair k p u v
  intro p hp
  simp [weightedPair, qVel, hu _ hp, leray]

theorem q_flux (hu : ∀ k ∉ S, u k = 0) :
    flux refDirection (qVel u) = qNorm (qPair S u u) := q_pair hu u

theorem q_cross (hu : ∀ k ∉ S, u k = 0) (hv : ∀ k ∉ S, v k = 0) :
    (-Complex.I) • (bilinear refDirection (qVel u) (qVel v) +
      bilinear refDirection (qVel v) (qVel u)) = qNorm (qPair S u v + qPair S v u) := by
  rw [smul_add, q_pair hu, q_pair hv, q_norm_add]

end
end PeriodicFlow
