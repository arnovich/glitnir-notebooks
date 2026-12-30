import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The inhomogeneous heat equation for one Fourier coefficient. The gain
from one derivative of the heat kernel is at most √T, uniformly in frequency.
All bounds include the zero frequency and the initial instant. -/

noncomputable section
namespace PeriodicFlow

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r T M s : ℝ} {h g : ℝ → E}

/-- Mild solution with initial value x, heat rate r² and input r • h. -/
def damped (r : ℝ) (x : E) (h : ℝ → E) (s : ℝ) : E :=
  Real.exp (-(r ^ 2) * s) • x +
    ∫ t in (0:ℝ)..s, (r * Real.exp (-(r ^ 2) * (s-t))) • h t

theorem damped_zero (r : ℝ) (x : E) (h : ℝ → E) : damped r x h 0 = x := by
  simp [damped]

/-- Integrating-factor form for differentiating without a parameter in the integral. -/
theorem damped_factor (r : ℝ) (x : E) (h : ℝ → E) (s : ℝ) :
    damped r x h s = Real.exp (-(r ^ 2) * s) •
      (x + ∫ t in (0:ℝ)..s, (r * Real.exp (r^2 * t)) • h t) := by
  rw [damped, smul_add, ← intervalIntegral.integral_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [smul_smul, mul_left_comm, ← Real.exp_add, show -(r^2) * (s-t) =
    -(r^2) * s + r^2 * t by ring]

theorem damped_continuous (r : ℝ) (x : E) (hh : ContinuousOn h (Icc 0 T)) :
    ContinuousOn (damped r x h) (Icc 0 T) := by
  let f := fun t => (r * Real.exp (r^2 * t)) • h t
  have cf : ContinuousOn f (Icc 0 T) := by unfold f; fun_prop
  have cp : ContinuousOn (fun s => ∫ t in (0:ℝ)..s, f t) (Icc 0 T) := by
    refine (intervalIntegral.continuousOn_primitive (μ := volume) cf.integrableOn_Icc).congr ?_
    exact fun _ hs => intervalIntegral.integral_of_le hs.1
  simp_rw [funext (damped_factor r x h)]
  exact ContinuousOn.smul (by fun_prop) (continuousOn_const.add cp)

theorem damped_deriv [CompleteSpace E] (r : ℝ) (x : E)
    (hs : s ∈ Ioo 0 T) (hh : ContinuousOn h (Icc 0 T)) :
    HasDerivAt (damped r x h) (r • h s - (r^2) • damped r x h s) s := by
  let f := fun t => (r * Real.exp (r^2 * t)) • h t
  have cf : ContinuousOn f (Icc 0 T) := by unfold f; fun_prop
  have hf := intervalIntegral.integral_hasDerivAt_right
    ((cf.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (cf.mono Ioo_subset_Icc_self) s hs)
    (cf.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have he : HasDerivAt (fun t => Real.exp (-(r^2) * t))
      (Real.exp (-(r^2) * s) * -(r^2)) s := by
    simpa using ((hasDerivAt_id' s).const_mul (-(r^2))).exp
  rw [funext (damped_factor r x h)]
  have heq : Real.exp (-(r^2) * s) • f s = r • h s := by
    unfold f
    rw [smul_smul, mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, mul_one]
  have result := he.smul (hf.const_add x)
  simp only [heq, mul_neg, neg_smul, mul_comm _ (r ^ 2), mul_smul, ← sub_eq_add_neg] at result
  exact result

/-- The nonnegative heat kernel integrates to at most √T, and after one
more frequency factor it integrates to at most one. -/
theorem damped_mass (hr : 0 ≤ r) (hs : s ∈ Icc 0 T) :
    let mass := ∫ t in (0:ℝ)..s, r * Real.exp (-(r^2) * (s-t))
    mass ≤ Real.sqrt T ∧ r * mass ≤ 1 := by
  let k := fun t => r * Real.exp (-(r^2) * (s-t))
  let mass := ∫ t in (0:ℝ)..s, k t
  have ck : Continuous k := by unfold k; fun_prop
  have hnon : 0 ≤ mass := by
    apply intervalIntegral.integral_nonneg hs.1
    exact fun _ _ => mul_nonneg hr (Real.exp_pos _).le
  have hrate : r * mass ≤ 1 := by
    let f := fun t => Real.exp (-(r^2) * (s-t))
    have hd (t : ℝ) : HasDerivAt f (r * k t) t := by
      unfold f k
      convert (((hasDerivAt_id' t).const_sub s).const_mul (-(r^2))).exp using 1
      ring
    unfold mass
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((continuous_const.mul ck).intervalIntegrable 0 s)]
    unfold f
    rw [sub_self, mul_zero, Real.exp_zero]
    exact sub_le_self _ (Real.exp_pos _).le
  have htime : mass ≤ s * r := by
    have hu : mass ≤ ∫ _ in (0:ℝ)..s, r := by
      apply intervalIntegral.integral_mono_on hs.1 (ck.intervalIntegrable 0 s)
        (continuous_const.intervalIntegrable 0 s)
      intro t ht
      apply mul_le_of_le_one_right hr
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (sub_nonneg.mpr ht.2))
    simpa using hu
  refine ⟨Real.le_sqrt_of_sq_le ?_, hrate⟩
  calc
    mass ^ 2 = mass * mass := sq _
    _ ≤ s * r * mass := mul_le_mul_of_nonneg_right htime hnon
    _ = s * (r * mass) := mul_assoc _ _ _
    _ ≤ s := mul_le_of_le_one_right hs.1 hrate
    _ ≤ T := hs.2

theorem damped_input (hr : 0 ≤ r) (hs : s ∈ Icc 0 T)
    (hh : ContinuousOn h (Icc 0 T)) (hM : ∀ t ∈ Icc (0:ℝ) T, ‖h t‖ ≤ M) :
    ‖∫ t in (0:ℝ)..s, (r * Real.exp (-(r^2) * (s-t))) • h t‖ ≤
      (∫ t in (0:ℝ)..s, r * Real.exp (-(r^2) * (s-t))) * M := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
  have hh' := hh.mono sub
  rw [← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
  apply intervalIntegral.integral_mono_on hs.1
    (ContinuousOn.intervalIntegrable_of_Icc hs.1 (by fun_prop))
    (ContinuousOn.intervalIntegrable_of_Icc hs.1 (by fun_prop))
  intro t ht
  have hk : 0 ≤ r * Real.exp (-(r^2) * (s-t)) := mul_nonneg hr (Real.exp_pos _).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (hM t (sub ht)) hk

theorem damped_majorant (x : E) (hr : 0 ≤ r) (hs : s ∈ Icc 0 T)
    (hh : ContinuousOn h (Icc 0 T)) (hM : ∀ t ∈ Icc (0:ℝ) T, ‖h t‖ ≤ M) :
    ‖damped r x h s‖ ≤ ‖x‖ + (∫ t in (0:ℝ)..s, r * Real.exp (-(r^2) * (s-t))) * M := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (damped_input hr hs hh hM))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) hs.1))

theorem damped_norm (x : E) (hr : 0 ≤ r) (hs : s ∈ Icc 0 T)
    (hh : ContinuousOn h (Icc 0 T)) (hM : ∀ t ∈ Icc (0:ℝ) T, ‖h t‖ ≤ M) :
    ‖damped r x h s‖ ≤ ‖x‖ + Real.sqrt T * M :=
  (damped_majorant x hr hs hh hM).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (damped_mass hr hs).1 ((norm_nonneg _).trans (hM s hs))))

theorem damped_weighted (x : E) (hr : 0 ≤ r) (hs : s ∈ Icc 0 T)
    (hh : ContinuousOn h (Icc 0 T)) (hM : ∀ t ∈ Icc (0:ℝ) T, ‖h t‖ ≤ M) :
    r * ‖damped r x h s‖ ≤ r * ‖x‖ + M := by
  refine (mul_le_mul_of_nonneg_left (damped_majorant x hr hs hh hM) hr).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_of_le_one_left
    ((norm_nonneg _).trans (hM s hs)) (damped_mass hr hs).2)

theorem damped_diff (x : E) (hr : 0 ≤ r) (hs : s ∈ Icc 0 T)
    (hh : ContinuousOn h (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hM : ∀ t ∈ Icc (0:ℝ) T, ‖h t - g t‖ ≤ M) :
    ‖damped r x h s - damped r x g s‖ ≤ Real.sqrt T * M := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
  have hh' := hh.mono sub
  have hg' := hg.mono sub
  have eq : damped r x h s - damped r x g s = damped r 0 (fun t => h t - g t) s := by
    simp only [damped, add_sub_add_left_eq_sub, smul_zero, zero_add, smul_sub]
    rw [intervalIntegral.integral_sub
      (ContinuousOn.intervalIntegrable_of_Icc hs.1 (by fun_prop))
      (ContinuousOn.intervalIntegrable_of_Icc hs.1 (by fun_prop))]
  rw [eq]
  simpa only [norm_zero, zero_add, Pi.sub_def] using damped_norm (0:E) hr hs (hh.sub hg) hM

end PeriodicFlow
