import PeriodicFlow.BandEmbedding

/-! Exact evaluation of both shear slots, with the signed derivative on
each y-band and no omitted outputs. -/
noncomputable section
namespace PeriodicFlow
open Real
open scoped InnerProductSpace

theorem strip_velocity {k : RefGrid} (h : inStrip k) (f : ℤ → ℝ) :
    velocity frequency (stripField f) k =
      f (k 0 * k 1) • EuclideanSpace.single (2:Fin 3) ((k 1:ℂ)/(2*Complex.I)) := by
  have hn : 0 < frequency k := zero_lt_one.trans_le (lattice_gap k (strip_ne h))
  rw [velocity, stripField, ite_eq_left h, stripUnit, smul_comm, smul_smul (frequency k),
    mul_inv_cancel₀ hn.ne', one_smul]

private theorem strip_shift (k : RefGrid) (j : ℤ) :
    inStrip (k - axisKey 0 j) ↔ inStrip k := by
  simp [inStrip, axisKey]

private theorem strip_slot (k : RefGrid) (j : ℤ) (f : ℤ → ℝ) (a : ℝ) (hk : inStrip k) :
    weightedPair refDirection (axisWave 0 1 1 a) (velocity frequency (stripField f)) k
      (axisKey 0 j) =
    (1/2 : ℂ) • (⟪refDirection k,axisWave 0 1 1 a (axisKey 0 j)⟫_ℂ •
      (f ((k 0-j)*k 1) • EuclideanSpace.single (2:Fin 3) ((k 1:ℂ)/(2*Complex.I)))) := by
  have hz : refDirection k 2 = 0 := by simp [refDirection,refVector,hk.2]
  rw [weightedPair, ite_eq_right (strip_ne hk), strip_velocity ((strip_shift k j).mpr hk)]
  simp [axisKey, leray, ← Complex.coe_smul, inner_smul_right,
    EuclideanSpace.inner_single_right,hz]

private theorem strip_bilinear (a : ℝ) (f : ℤ → ℝ) (k : RefGrid) :
    bilinear refDirection (axisWave 0 1 1 a) (velocity frequency (stripField f)) k =
    weightedPair refDirection (axisWave 0 1 1 a) (velocity frequency (stripField f)) k
      (axisKey 0 1) +
    weightedPair refDirection (axisWave 0 1 1 a) (velocity frequency (stripField f)) k
      (axisKey 0 (-1)) := by
  unfold bilinear
  rw [tsum_eq_sum (s := {axisKey 0 1, axisKey 0 (-1)}), Finset.sum_pair (by decide +kernel)]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at hp
  have hz : axisWave 0 1 1 a p = 0 := by simp [axisWave,axisMode,hp.1,hp.2]
  simp [weightedPair,hz,leray]

theorem strip_action (a t : ℝ) (u : ℤ → ℝ → ℝ) :
    exp (-t) • drivenCross (axisWave 0 1 1 a) (stripField (fun j => u j t)) =
      stripField (fun j => shearAction a u j t) := by
  let f := fun j => u j t
  funext k
  rw [drivenCross,unit_velocity,dual_bilinear_comm (axisWave 0 1 1 a)
    (velocity frequency (stripField f)), Pi.smul_apply, Pi.smul_apply, Pi.add_apply,
    strip_bilinear]
  by_cases hk : inStrip k
  · have ne : axisKey 0 1 ≠ axisKey 0 (-1) := by decide +kernel
    have e₁ : axisWave 0 1 1 a (axisKey 0 1) =
        EuclideanSpace.single 1 ((a:ℂ)/(2*Complex.I)) := by simp [axisWave,axisMode,ne]
    have e₂ : axisWave 0 1 1 a (axisKey 0 (-1)) =
        EuclideanSpace.single 1 (-((a:ℂ)/(2*Complex.I))) := by simp [axisWave,axisMode,ne.symm]
    rw [strip_slot k 1 _ _ hk,strip_slot k (-1) _ _ hk,e₁,e₂,
      EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right, ref_conj,
      stripField, ite_eq_left hk]
    have d : refDirection k 1 = ((frequency k)⁻¹ : ℝ) * (k 1:ℂ) := by
      simp [frequency,refDirection,refVector,Complex.real_smul]
    rw [d]
    ext i
    by_cases hz : i = 2 <;> rcases hk.1 with h | h <;>
      simp [stripUnit,PiLp.smul_apply, hz, h, shearAction,Complex.real_smul, sub_eq_add_neg,
        div_eq_mul_inv,Complex.inv_I] <;> ring_nf <;>
      rw [show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring] <;> ring
  have vanish (j : ℤ) :
      weightedPair refDirection (axisWave 0 1 1 a) (velocity frequency (stripField f)) k
        (axisKey 0 j) = 0 := by
    have z : stripField f (k-axisKey 0 j) = 0 := by simp [stripField,strip_shift,hk]
    simp [weightedPair,velocity,z,leray]
  rw [vanish,vanish,stripField, ite_eq_right hk]
  simp

end PeriodicFlow
