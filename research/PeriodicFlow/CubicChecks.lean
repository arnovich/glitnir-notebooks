import PeriodicFlow.DrivenMode
import PeriodicFlow.RatBounds
import PeriodicFlow.DrivenPath

/-! A lower bound on the old mixed residual and finite identities for
the extra correction. At frequency zero the normalized mode vanishes. -/
namespace PeriodicFlow

def floorOK (k : RefGrid) (v : QVec) (c : ℚ) : Prop :=
  0 ≤ c ∧ (k = 0 → c = 0) ∧ c^2 * waveSq k ≤ ∑ j, (v j)^2

instance (k : RefGrid) (v : QVec) (c : ℚ) : Decidable (floorOK k v c) := by
  unfold floorOK
  infer_instance

theorem floor_normal {k : RefGrid} {v : QVec} {c : ℚ} (h : floorOK k v c) :
    (c : ℝ) ≤ ‖(frequency k)⁻¹ • oddVec v‖ := by
  by_cases hk : k = 0
  · simp [h.2.1 hk]
  have hp : 0 < frequency k := lt_of_lt_of_le zero_lt_one (lattice_gap k hk)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), le_inv_mul_iff₀ hp, mul_comm]
  apply (sq_le_sq₀ (mul_nonneg (Rat.cast_nonneg.mpr h.1) hp.le) (norm_nonneg _)).mp
  rw [mul_pow, ← wave_sq, EuclideanSpace.norm_sq_eq]
  simp [oddVec, Complex.norm_ratCast, sq_abs]
  exact_mod_cast h.2.2

theorem q_norm_floor (S : Finset RefGrid) (u : QField) (f : RefGrid → ℚ)
    (supp : ∀ k ∉ S, u k = 0) (test : ∀ k ∈ S, floorOK k (u k) (f k)) :
    ((∑ k ∈ S, f k : ℚ) : ℝ) ≤ mass (qNorm u) := by
  rw [mass, tsum_eq_sum (s := S) (fun k hk => by rw [q_off supp k hk, norm_zero]), Rat.cast_sum]
  exact Finset.sum_le_sum fun k hk => floor_normal (test k hk)

def qMixed (S : Finset RefGrid) (a b : QField) := qPair S a b + qPair S b a

variable {S : Finset RefGrid} {a b : QField}

theorem mixed_off (sa : ∀ k ∉ S, a k = 0) (sb : ∀ k ∉ S, b k = 0) :
    ∀ k ∉ sumSupport S, qMixed S a b k = 0 := by
  intro k hk
  rw [qMixed, Pi.add_apply, q_pair_off sb _ k hk, q_pair_off sa _ k hk, add_zero]

theorem mixed_norm (sa : ∀ k ∉ S, a k = 0) (sb : ∀ k ∉ S, b k = 0)
    (za : a 0 = 0) (zb : b 0 = 0) :
    drivenCross (qNorm a) (qNorm b) = qNorm (qMixed S a b) := by
  rw [drivenCross, q_velocity za, q_velocity zb, q_cross sa sb, qMixed]

theorem checked_flux (sa : ∀ k ∉ S, a k = 0) (sb : ∀ k ∉ S, b k = 0) (za : a 0 = 0)
    (aa : ∀ k ∈ sumSupport S, qPair S a a k = b k) :
    flux refDirection (velocity frequency (qNorm a)) = qNorm b := by
  rw [q_velocity za, q_flux sa]
  congr 1
  funext k
  by_cases hk : k ∈ sumSupport S
  · exact aa k hk
  have off : k ∉ S := fun h => hk (Finset.mem_union.mpr (Or.inl h))
  rw [q_pair_off sa _ k hk, sb k off]

theorem checked_zero (sa : ∀ k ∉ S, a k = 0) (za : a 0 = 0)
    (aa : ∀ k ∈ sumSupport S, qPair S a a k = 0) :
    flux refDirection (velocity frequency (qNorm a)) = 0 := by
  rw [checked_flux (b := 0) sa (fun _ _ => rfl) za aa]
  funext k
  simp [qNorm, qVel, inverseWeight]

theorem checked_mixed_zero (sa : ∀ k ∉ S, a k = 0) (sb : ∀ k ∉ S, b k = 0)
    (za : a 0 = 0) (zb : b 0 = 0) (ab : ∀ k ∈ sumSupport S, qMixed S a b k = 0) :
    drivenCross (qNorm a) (qNorm b) = 0 := by
  rw [mixed_norm sa sb za zb]
  funext k
  have z : qMixed S a b k = 0 := by
    by_cases hk : k ∈ sumSupport S
    · exact ab k hk
    exact mixed_off sa sb _ hk
  simp [qNorm, qVel, inverseWeight, z]

end PeriodicFlow
