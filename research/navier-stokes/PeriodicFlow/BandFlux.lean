import PeriodicFlow.DrivenPath
import PeriodicFlow.AxisData

/-! Advecting a vertical field with the horizontal shear preserves the two
y frequencies and the vertical polarization. The sole derivative multiplier
after pressure projection is the signed y frequency, of absolute value one. -/
namespace PeriodicFlow
open scoped InnerProductSpace

def Vertical (w : Spectrum) : Prop :=
  ∀ k, w k ≠ 0 → (k 1 = 1 ∨ k 1 = -1) ∧ k 2 = 0 ∧ w k 0 = 0 ∧ w k 1 = 0

theorem unit_velocity (i j : Fin 3) (a : ℝ) :
    velocity frequency (axisWave i j 1 a) = axisWave i j 1 a := by
  funext k
  by_cases h : axisWave i j 1 a k = 0
  · simp [velocity, h]
  rw [velocity, axis_support i j 1 a (by decide) k h, Int.cast_one, one_smul]

private theorem axis_components (i j l : Fin 3) (a : ℝ) (k : RefGrid) (h : l ≠ j) :
    axisWave i j 1 a k l = 0 := by
  simp only [axisWave, axisMode, Pi.add_apply]
  split_ifs <;> simp [EuclideanSpace.single, h]

private theorem axis_keys (i j : Fin 3) (a : ℝ) (k : RefGrid) (h : axisWave i j 1 a k ≠ 0) :
    k = axisKey i 1 ∨ k = axisKey i (-1) := by
  by_contra! hz
  exact h (by simp [axisWave, axisMode, hz.1, hz.2])

theorem vertical_axis (b : ℝ) : Vertical (axisWave 1 2 1 b) := by
  intro k hk
  refine ⟨?_, ?_, axis_components _ _ _ _ _ (by decide), axis_components _ _ _ _ _ (by decide)⟩
  · rcases axis_keys _ _ _ _ hk with rfl | rfl <;> simp [axisKey]
  rcases axis_keys _ _ _ _ hk with rfl | rfl <;> simp [axisKey]

private theorem raw_single {j : Fin 3} {v : RefSpace} (hv : ∀ i ≠ j, v i = 0) :
    v = EuclideanSpace.single j (v j) := by
  ext i
  by_cases h : i = j <;> simp [EuclideanSpace.single, h, hv]

private theorem pure_inner {j : Fin 3} {v : RefSpace} {k : RefGrid}
    (hv : ∀ i ≠ j, v i = 0) (hk : k j = 0) : ⟪refDirection k,v⟫_ℂ = 0 := by
  rw [raw_single hv, EuclideanSpace.inner_single_right]
  simp [refDirection, refVector, hk]

private theorem pure_zero {w : Spectrum} (j : Fin 3)
    (hw : ∀ k, w k ≠ 0 → k j = 0 ∧ ∀ i ≠ j, w k i = 0) :
    flux refDirection (velocity frequency w) = 0 := by
  funext k
  have zero : ∀ p, weightedPair refDirection (velocity frequency w)
      (velocity frequency w) k p = 0 := by
    intro p
    by_cases h₁ : w p = 0
    · simp [weightedPair, velocity, h₁, leray]
    by_cases h₂ : w (k-p) = 0
    · simp [weightedPair, velocity, h₂, leray]
    obtain ⟨hp, vp⟩ := hw _ h₁
    obtain ⟨hq, vq⟩ := hw _ h₂
    simp only [Pi.sub_apply, hp, sub_zero] at hq
    simp [weightedPair, velocity, ← Complex.coe_smul, inner_smul_right,
      pure_inner vp hq, pure_inner vq hq]
  simp [flux, bilinear, zero]

theorem shear_flux_zero (a : ℝ) :
    flux refDirection (velocity frequency (axisWave 0 1 1 a)) = 0 := by
  apply pure_zero 1
  intro k hk
  refine ⟨?_, fun _ hi => axis_components _ _ _ _ _ hi⟩
  rcases axis_keys _ _ _ _ hk with rfl | rfl <;> simp [axisKey]

variable {w : Spectrum}

private theorem vertical_components (hw : Vertical w) (k : RefGrid) (hk : w k ≠ 0) :
    ∀ i ≠ (2 : Fin 3), w k i = 0 := by
  intro i hi
  fin_cases i
  · exact (hw k hk).2.2.1
  · exact (hw k hk).2.2.2
  exact (hi rfl).elim

theorem Vertical.flux_zero (hw : Vertical w) :
    flux refDirection (velocity frequency w) = 0 :=
  pure_zero 2 fun k hk => ⟨(hw k hk).2.1, vertical_components hw k hk⟩

private theorem nonzero_slot {k p : RefGrid} {a : ℝ} (hw : Vertical w)
    (hp : axisWave 0 1 1 a p ≠ 0) (hq : w (k-p) ≠ 0) :
    (k 1 = 1 ∨ k 1 = -1) ∧ k 2 = 0 := by
  obtain ⟨hy,hz,_⟩ := hw _ hq
  have straight : p 1 = 0 ∧ p 2 = 0 := by
    rcases axis_keys _ _ _ _ hp with rfl | rfl <;> simp [axisKey]
  simpa only [Pi.sub_apply, straight.1, straight.2, sub_zero] using And.intro hy hz

private theorem slot_formula {k p : RefGrid} {a : ℝ} (hw : Vertical w)
    (hp : axisWave 0 1 1 a p ≠ 0) (hq : w (k-p) ≠ 0) :
    weightedPair refDirection (axisWave 0 1 1 a) (velocity frequency w) k p =
      (1/2 : ℂ) • (⟪refDirection k,axisWave 0 1 1 a p⟫_ℂ • (velocity frequency w (k-p))) := by
  obtain ⟨hy,hz⟩ := nonzero_slot hw hp hq
  have hk : k ≠ 0 := by rintro rfl; simp at hy
  have orth : ⟪refDirection k,velocity frequency w (k-p)⟫_ℂ = 0 := by
    rw [velocity, ← Complex.coe_smul, inner_smul_right,
      pure_inner (vertical_components hw _ hq) hz, mul_zero]
  simp [weightedPair, hk, leray, orth]

private theorem slot_norm {k : RefGrid} {v : RefSpace} (hv : ∀ i ≠ (1:Fin 3), v i = 0)
    (hy : k 1 = 1 ∨ k 1 = -1) : frequency k * ‖⟪refDirection k,v⟫_ℂ‖ = ‖v‖ := by
  have hk : k ≠ 0 := by rintro rfl; simp at hy
  have ht := mt (ref_length_zero k).mp hk
  unfold refVector at ht
  rw [raw_single hv, EuclideanSpace.inner_single_right]
  rcases hy with hy | hy <;>
    simp [frequency, refDirection, refVector, hy, EuclideanSpace.single,
      mul_comm, mul_left_comm, mul_inv_cancel₀ ht]

private theorem slot_bound (hw : Vertical w) (a : ℝ) (k p : RefGrid) :
    2 * frequency k *
      ‖weightedPair refDirection (axisWave 0 1 1 a) (velocity frequency w) k p‖ ≤
      ‖axisWave 0 1 1 a p‖ * ‖velocity frequency w (k-p)‖ := by
  by_cases hp : axisWave 0 1 1 a p = 0
  · simp [weightedPair, hp, leray]
  by_cases hq : w (k-p) = 0
  · simp [weightedPair, velocity, hq, leray]
  have hv : ∀ i ≠ (1:Fin 3), axisWave 0 1 1 a p i = 0 :=
    fun i hi => axis_components _ _ i _ _ hi
  rw [slot_formula hw hp hq, norm_smul, norm_div, norm_one, Complex.norm_ofNat, norm_smul,
    ← slot_norm hv (nonzero_slot hw hp hq).1]
  exact le_of_eq (by ring)

theorem Vertical.cross (hw : Vertical w) (a : ℝ) :
    Vertical (drivenCross (axisWave 0 1 1 a) w) := by
  intro k
  let f := weightedPair refDirection (axisWave 0 1 1 a) (velocity frequency w) k
  have pair (p : RefGrid) (h : f p ≠ 0) :
      ((k 1 = 1 ∨ k 1 = -1) ∧ k 2 = 0) ∧ f p 0 = 0 ∧ f p 1 = 0 := by
    have hp : axisWave 0 1 1 a p ≠ 0 := fun h₀ => h (by simp [f, weightedPair, h₀, leray])
    have hq : w (k-p) ≠ 0 :=
      fun h₀ => h (by simp [f, weightedPair, velocity, h₀, leray])
    refine ⟨nonzero_slot hw hp hq, ?_⟩
    unfold f
    rw [slot_formula hw hp hq]
    simp [velocity, (hw _ hq).2.2.1, (hw _ hq).2.2.2]
  have zero (p : RefGrid) : f p 0 = 0 ∧ f p 1 = 0 := by
    by_cases h : f p = 0
    · simp [h]
    exact (pair p h).2
  have eq : bilinear refDirection (axisWave 0 1 1 a) (velocity frequency w) k =
      f (axisKey 0 1) + f (axisKey 0 (-1)) := by
    change (∑' p, f p) = _
    rw [tsum_eq_sum (s := {axisKey 0 1, axisKey 0 (-1)}), Finset.sum_pair (by decide +kernel)]
    intro p hp
    have hz : axisWave 0 1 1 a p = 0 := by
      by_contra hn
      exact hp (by simpa only [Finset.mem_insert, Finset.mem_singleton] using axis_keys _ _ _ _ hn)
    simp [f, weightedPair, hz, leray]
  rw [drivenCross, unit_velocity,
    dual_bilinear_comm (axisWave 0 1 1 a) (velocity frequency w),
    Pi.smul_apply, Pi.add_apply, eq]
  intro hk
  have some : ∃ p, f p ≠ 0 := by
    by_contra! h
    simp [h] at hk
  obtain ⟨p,hp⟩ := some
  refine ⟨(pair p hp).1.1, (pair p hp).1.2, ?_⟩
  simp [zero]

theorem Vertical.bound {S : Finset RefGrid} (hw : Vertical w) (a : ℝ)
    (hs : ∀ k ∉ S, w k = 0) :
    mass (velocity frequency (drivenCross (axisWave 0 1 1 a) w)) ≤
      |a| * mass (velocity frequency w) := by
  let A := axisWave 0 1 1 a
  let B := velocity frequency w
  have hA : Summable fun p => ‖A p‖ :=
    (mass_add _ _ (axisMode_series _ _ _) (axisMode_series _ _ _)).1
  have hB := velocity_series hs
  let index := (Equiv.prodComm RefGrid RefGrid).trans ((Equiv.refl RefGrid).prodShear Equiv.subRight)
  let f : RefGrid × RefGrid → ℝ := fun z => ‖A z.1‖ * ‖B z.2‖
  let g : RefGrid × RefGrid → ℝ := fun z => f (index z)
  have hf : Summable f := hA.mul_of_nonneg hB (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hg : Summable g := index.summable_iff.mpr hf
  have hg0 : 0 ≤ g := fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨fibers, outer⟩ := (summable_prod_of_nonneg hg0).mp hg
  have perMode (k : RefGrid) :
      ‖velocity frequency (drivenCross (axisWave 0 1 1 a) w) k‖ ≤ ∑' p, g (k,p) := by
    have bound (p : RefGrid) :
        ‖(2 * frequency k) • weightedPair refDirection A B k p‖ ≤ g (k,p) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (frequency_nonneg k))]
      exact slot_bound hw a k p
    have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound (fibers k)
    have est := (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum bound (fibers k))
    rw [((convolution_bound _ A B ref_direction_unit hA hB).1 k).tsum_const_smul] at est
    rw [velocity, drivenCross, unit_velocity, dual_bilinear_comm A B, Pi.smul_apply,
      Pi.add_apply, ← two_smul ℝ, smul_comm (frequency k), norm_smul, norm_neg, Complex.norm_I,
      one_mul, ← mul_smul, mul_comm (frequency k)]
    exact est
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) perMode outer
  refine (s.tsum_le_tsum perMode outer).trans ?_
  rw [← hg.tsum_prod, index.tsum_eq f]
  refine le_trans (le_of_eq (hA.tsum_mul_tsum hB hf).symm) ?_
  exact mul_le_mul_of_nonneg_right (axis_size 0 1 1 a) (mass_nonneg B)

end PeriodicFlow
