import PeriodicFlow.CubicChecks

/-! On squared frequencies one and five the distance to the cubic
decay rate three is two. Cancelling the mixed term by a different cubic
coefficient incurs at least the missing amount in the Laplacian term. -/
namespace PeriodicFlow

theorem mixed_shells {S : Finset RefGrid} {a b : QField} (sa : ∀ k ∉ S, a k = 0)
    (sb : ∀ k ∉ S, b k = 0) (za : a 0 = 0) (zb : b 0 = 0)
    (test : ∀ k ∈ sumSupport S, qMixed S a b k = 0 ∨ waveSq k = 1 ∨ waveSq k = 5) :
    ∀ k, drivenCross (qNorm a) (qNorm b) k ≠ 0 →
      frequency k ^ 2 = 1 ∨ frequency k ^ 2 = 5 := by
  rw [mixed_norm sa sb za zb]
  intro k hk
  have nz : qMixed S a b k ≠ 0 := by
    intro eq
    exact hk (by simp [qNorm, inverseWeight, qVel, eq])
  have inside : k ∈ sumSupport S := by
    by_contra off
    exact nz (mixed_off sa sb _ off)
  rw [← wave_sq]
  exact_mod_cast (test k inside).resolve_left nz

private theorem mode_triangle (k : RefGrid) (M P : Spectrum)
    (shell : M k ≠ 0 → frequency k ^ 2 = 1 ∨ frequency k ^ 2 = 5) :
    ‖M k‖ ≤ ‖(M - (2:ℝ) • P) k‖ + ‖(supportLap P - (3:ℝ) • P) k‖ := by
  by_cases hk : M k = 0
  · rw [hk, norm_zero]
    positivity
  have lap : ‖(2:ℝ) • P k‖ = ‖(supportLap P - (3:ℝ) • P) k‖ := by
    rw [Pi.sub_apply, supportLap, Pi.smul_apply, ← sub_smul, norm_smul, norm_smul]
    rcases shell hk with h | h <;> norm_num [h]
  rw [← lap, Pi.sub_apply, Pi.smul_apply]
  simpa only [sub_add_cancel] using norm_add_le (M k - (2:ℝ) • P k) ((2:ℝ) • P k)

theorem driven_cross_series {SA SB : Finset RefGrid} {A B : Spectrum}
    (sa : ∀ k ∉ SA, A k = 0) (sb : ∀ k ∉ SB, B k = 0) :
    Summable fun k => ‖drivenCross A B k‖ := by
  have pair {v w : Spectrum} (hv : Summable fun k => ‖v k‖) (hw : Summable fun k => ‖w k‖) :
      Summable fun k => ‖bilinear refDirection v w k‖ := by
    unfold bilinear
    exact (convolution_bound refDirection v w ref_direction_unit hv hw).2.1
  have va := velocity_series sa
  have vb := velocity_series sb
  simp only [drivenCross, Pi.smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (mass_add _ _ (pair va vb) (pair vb va)).1

theorem cubic_triangle {SA SB SP : Finset RefGrid} {A B P : Spectrum}
    (sa : ∀ k ∉ SA, A k = 0) (sb : ∀ k ∉ SB, B k = 0) (sp : ∀ k ∉ SP, P k = 0)
    (shells : ∀ k, drivenCross A B k ≠ 0 → frequency k ^ 2 = 1 ∨ frequency k ^ 2 = 5) :
    mass (drivenCross A B) ≤ mass (drivenCross A B - (2:ℝ) • P) +
      mass (supportLap P - (3:ℝ) • P) := by
  have mixed := driven_cross_series sa sb
  have raised : Summable fun k => ‖((2:ℝ) • P) k‖ :=
    summable_of_ne_finset_zero (s := SP) fun k hk => by simp [sp k hk]
  have first : Summable fun k => ‖(drivenCross A B - (2:ℝ) • P) k‖ :=
    (mixed.of_norm.sub raised.of_norm).norm
  have second : Summable fun k => ‖(supportLap P - (3:ℝ) • P) k‖ :=
    summable_of_ne_finset_zero (s := SP) fun k hk => by simp [supportLap, sp k hk]
  unfold mass
  rw [← first.tsum_add second]
  exact mixed.tsum_le_tsum (fun k => mode_triangle k _ _ (shells k)) (first.add second)

end PeriodicFlow
