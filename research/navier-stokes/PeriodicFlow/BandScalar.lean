import PeriodicFlow.Compare

/-! Bound the mixed term in the balance between two Galerkin paths.
The comparison uses only the integrated square of their mean amplitude. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem band_young {q Y M v : ℝ} (c : ℝ) (hq : 0 ≤ q) (hy : 0 ≤ Y)
    (interp : v ^ 2 ≤ q * Y) :
    c * (M * v) ≤ Y + c ^ 2 * (M ^ 2 / 4 * q) := by
  rcases hq.eq_or_lt with h|h
  · have zero : v = 0 := by nlinarith
    simpa [← h, zero] using hy
  apply le_of_mul_le_mul_left _ h
  linarith only [sq_nonneg (c * M * q - 2 * v), interp]

/-- First majorize the error by a primitive, then use the same primitive
to bound the accumulated mixed term without differentiating the error. -/
theorem band_scalar {q Y M v : ℝ → ℝ} {a T : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ a)
    (cq : ContinuousOn q (Icc 0 T)) (cy : ContinuousOn Y (Icc 0 T))
    (cm : ContinuousOn M (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T))
    (nn : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ q t ∧ 0 ≤ Y t ∧ v t ^ 2 ≤ q t * Y t)
    (bal : ∀ t ∈ Icc (0:ℝ) T, q t + (∫ s in (0:ℝ)..t, Y s) ≤
      a + ∫ s in (0:ℝ)..t, M s * v s) :
    (∫ s in (0:ℝ)..T, M s * v s) ≤
      a * (4 * Real.exp ((∫ s in (0:ℝ)..T, M s ^ 2) / 4) - 3) := by
  let k := fun s => M s ^ 2 / 4
  let W := fun t => a + ∫ s in (0:ℝ)..t, k s * q s
  have ck : ContinuousOn k (Icc 0 T) := (cm.pow 2).div_const 4
  have pos (s : ℝ) (_ : s ∈ Icc (0:ℝ) T) : 0 ≤ k s :=
    div_nonneg (sq_nonneg _) (by norm_num)
  have young (c t : ℝ) (mem : t ∈ Icc (0:ℝ) T) :
      c * (∫ s in (0:ℝ)..t, M s * v s) ≤
        (∫ s in (0:ℝ)..t, Y s) + c ^ 2 * (∫ s in (0:ℝ)..t, k s * q s) := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) mem.2
    have iy := (cy.mono sub).intervalIntegrable_of_Icc (μ := volume) mem.1
    have ik : IntervalIntegrable (fun s => k s * q s) volume 0 t :=
      ((ck.mul cq).mono sub).intervalIntegrable_of_Icc mem.1
    have im : IntervalIntegrable (fun s => M s * v s) volume 0 t :=
      ((cm.mul cv).mono sub).intervalIntegrable_of_Icc mem.1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add iy (ik.const_mul _)]
    refine intervalIntegral.integral_mono_on mem.1 (im.const_mul c) (iy.add (ik.const_mul _)) ?_
    intro s hs
    obtain ⟨hq,hy,interp⟩ := nn s (sub hs)
    exact band_young c hq hy interp
  have maj (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) : q t ≤ W t := by
    unfold W
    linarith only [bal t mem, young 1 t mem]
  have cw : ContinuousOn W (Icc 0 T) := by
    have prim := intervalIntegral.continuousOn_primitive_interval'
      ((ck.mul cq).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rw [uIcc_of_le ht] at prim
    exact continuousOn_const.add prim
  have step (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) :
      W t ≤ a + ∫ s in (0:ℝ)..t, k s * W s := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) mem.2
    refine add_le_add_right (intervalIntegral.integral_mono_on mem.1
      (((ck.mul cq).mono sub).intervalIntegrable_of_Icc mem.1)
      (((ck.mul cw).mono sub).intervalIntegrable_of_Icc mem.1) ?_) _
    exact fun s hs => mul_le_mul_of_nonneg_left (maj s (sub hs)) (pos s (sub hs))
  have cap := integral_comparison ha ht cw ck pos step
  unfold W at cap
  rw [← intervalIntegral.integral_div]
  have last := right_mem_Icc.mpr ht
  change _ ≤ a * (4 * Real.exp (∫ s in (0:ℝ)..T, k s) - 3)
  linarith only [cap, bal T last, (nn T last).1, young 2 T last]

end PeriodicFlow
