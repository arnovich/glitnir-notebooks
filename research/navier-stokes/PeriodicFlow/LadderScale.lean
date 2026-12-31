import PeriodicFlow.OrderFamily

/-! Scale one unit-amplitude Fourier calculation to arbitrary signed amplitudes.
Only horizontal advection acts on a vertical mode. -/
noncomputable section
namespace PeriodicFlow

def ladderCenter (a b : ℝ) : Spectrum := axisWave 0 1 1 a + axisWave 1 2 1 b

def ladderResponse (a b : ℝ) : Spectrum :=
  flux refDirection (velocity frequency (ladderCenter a b))

def ladderAxes : Finset RefGrid :=
  {axisKey 0 1, axisKey 0 (-1)} ∪ ({axisKey 1 1, axisKey 1 (-1)} : Finset RefGrid)

theorem ladder_support (a b : ℝ) :
    (∀ k ∉ ladderAxes, ladderCenter a b k = 0) ∧
    ∀ k ∉ sumSupport ladderAxes, ladderResponse a b k = 0 := by
  have tr := (axis_trial 0 1 a).combine (axis_trial 1 2 b)
  constructor
  · intro k hk
    simpa [ladderCenter] using tr.support 0 k hk
  intro k hk
  simpa [ladderResponse,ladderCenter,residualDefect] using tr.defect_zero 0 k hk

private theorem scale_axis (i j : Fin 3) (a : ℝ) :
    axisWave i j 1 a = a • axisWave i j 1 1 := by
  funext k
  ext l
  simp only [axisWave,axisMode,Pi.add_apply,Pi.smul_apply,Complex.ofReal_one]
  split_ifs <;>
    simp [EuclideanSpace.single,PiLp.smul_apply,Complex.real_smul,div_eq_mul_inv,Complex.inv_I]

private theorem scale_cross (A B : Spectrum) (a b : ℝ) :
    drivenCross (a • A) (b • B) = (a*b) • drivenCross A B := by
  rw [drivenCross,drivenCross,order_vel_scale,order_vel_scale,scale_first,scale_last,
    scale_first,scale_last,smul_smul,smul_smul,mul_comm b a,← smul_add,smul_comm]

private theorem mixed (X Y : Spectrum) {S T : Finset RefGrid}
    (sa : ∀ k ∉ S, X k = 0) (sb : ∀ k ∉ T, Y k = 0)
    (fx : flux refDirection (velocity frequency X) = 0)
    (fy : flux refDirection (velocity frequency Y) = 0) :
    flux refDirection (velocity frequency (X+Y)) = drivenCross X Y := by
  rw [order_vel_add]
  simpa only [drivenCross,one_smul,one_pow,mul_one,fx,fy,zero_add,add_zero] using
    mixed_flux (velocity_series sa) (velocity_series sb) 1 1

private theorem axes_cross (a b : ℝ) :
    ladderResponse a b = drivenCross (axisWave 0 1 1 a) (axisWave 1 2 1 b) := by
  apply mixed _ _ (S := {axisKey 0 1,axisKey 0 (-1)}) (T := {axisKey 1 1,axisKey 1 (-1)})
    _ _ (shear_flux_zero a) (vertical_axis b).flux_zero
  · intro k hk
    simpa using (axis_trial 0 1 a).support 0 k hk
  intro k hk
  simpa using (axis_trial 1 2 b).support 0 k hk

theorem ladder_response (a b : ℝ) :
    ladderResponse a b = (a*b) • ladderResponse 1 1 := by
  rw [axes_cross,axes_cross 1 1,scale_axis 0 1 a,scale_axis 1 2 b,scale_cross]

private theorem vert_add {U V : Spectrum} (hu : Vertical U) (hv : Vertical V) :
    Vertical (U+V) := by
  intro k hk
  rw [Pi.add_apply] at hk ⊢
  by_cases h : U k = 0
  · rw [h,zero_add] at hk ⊢
    exact hv k hk
  by_cases e : V k = 0
  · rw [e,add_zero]
    exact hu k h
  obtain ⟨hy,hz,h0,h1⟩ := hu k h
  obtain ⟨_,_,g0,g1⟩ := hv k e
  exact ⟨hy,hz,by simp [h0,g0],by simp [h1,g1]⟩

private theorem horizontal (a b : ℝ) :
    drivenCross (ladderCenter a b) (ladderResponse a b) =
      drivenCross (axisWave 0 1 1 a) (ladderResponse a b) := by
  have sa : ∀ k ∉ ({axisKey 0 1,axisKey 0 (-1)} : Finset RefGrid), axisWave 0 1 1 a k = 0 := by
    intro k hk
    simpa using (axis_trial 0 1 a).support 0 k hk
  have sb : ∀ k ∉ ({axisKey 1 1,axisKey 1 (-1)} : Finset RefGrid), axisWave 1 2 1 b k = 0 := by
    intro k hk
    simpa using (axis_trial 1 2 b).support 0 k hk
  have sc := (ladder_support a b).2
  have vert : Vertical (ladderResponse a b) := by
    rw [axes_cross]
    exact (vertical_axis b).cross a
  have comm (A B : Spectrum) : drivenCross A B = drivenCross B A := by
    rw [drivenCross,drivenCross,add_comm]
  rw [ladderCenter,comm,order_cross_add sc sa sb,comm (ladderResponse a b) (axisWave 1 2 1 b),
    ← mixed _ _ sb sc (vertical_axis b).flux_zero vert.flux_zero,
    (vert_add (vertical_axis b) vert).flux_zero,add_zero,comm]

theorem ladder_scale (a b : ℝ) :
    drivenCross (ladderCenter a b) (ladderResponse a b) =
      (a^2*b) • drivenCross (ladderCenter 1 1) (ladderResponse 1 1) := by
  rw [horizontal,horizontal 1 1,scale_axis 0 1 a,ladder_response a b,scale_cross,
    ← mul_assoc,← sq]

end PeriodicFlow
