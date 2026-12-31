import SilentMove.Sharp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The next resonance

For a fixed distance, every direction of the residual vector has the same
universal bound. Compare a translated velocity profile with a single sector
of a circle. Then repeat that sector at any integer frequency.
-/
noncomputable section
namespace SilentMove
open Real MeasureTheory Set

variable {u : ℝ → ℝ} {a D T : ℝ} {n : ℕ}

private theorem project_gate {δ : ℝ} (hl : 0 ≤ δ) (hr : δ ≤ π) :
    (∫ t in (0:ℝ)..turn, gate δ t * cos t) = -2 * sin δ := by
  have he : EqOn (fun t => gate δ t * cos t) ((Ioo δ (turn-δ)).indicator cos) window := by
    intro t ht
    rw [window,uIcc_of_le two_pi_pos.le] at ht
    simp only [gate,indicator,gate_open ht hl hr]
    split <;> simp
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_of_le two_pi_pos.le,
    setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr (show
      Ioo δ (turn-δ) ⊆ Ioc (0:ℝ) turn from fun t ht => ⟨hl.trans_lt ht.1,by linarith [ht.2]⟩),
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
      (show δ ≤ turn-δ by unfold turn; linarith),integral_cos]
  unfold turn
  rw [sin_two_pi_sub]
  ring

private theorem average {f : ℝ → ℝ} (hf : Function.Periodic f turn)
    (hi : IntegrableSpeed f) (hn : 0 < n) (φ : ℝ) :
    (∫ t in (0:ℝ)..turn, f (n*t+φ)) = ∫ t in (0:ℝ)..turn, f t := by
  have h := hf.intervalIntegral_add_zsmul_eq (n : ℤ) φ (hf.intervalIntegrable₀ two_pi_pos.ne' hi)
  simp only [zsmul_eq_mul,Int.cast_natCast,hf.intervalIntegral_add_eq φ 0,zero_add] at h
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun s => f (s+φ)) hn',
    intervalIntegral.integral_comp_add_right,mul_zero,zero_add,add_comm _ φ,h,smul_eq_mul,
    inv_mul_cancel_left₀ hn']

theorem comb_next (hn : 0 < n) {δ : ℝ} (hl : 0 ≤ δ) (hr : δ ≤ π) :
    C (comb n δ) n = -2*sin δ := by
  have hp := (gate_period δ).mul cos_periodic
  have hi := (gate_int δ 0 turn).mul_continuousOn continuous_cos.continuousOn
  have he := average hp hi hn 0
  simpa only [C,cInt,comb,Pi.mul_apply,add_zero] using he.trans (project_gate hl hr)

/-- Sharp projection bound. The input need not quiet any mode. -/
theorem projection (hu : Command T u) (hn : 0 < n) {δ : ℝ} (hl : 0 ≤ δ) (hr : δ ≤ π)
    (hd : distance u = turn-2*δ) (φ : ℝ) :
    -2*sin δ ≤ C u n * cos φ - S u n * sin φ := by
  let m (s : ℝ) := min (cos s - cos δ) 0
  have hmc : Continuous m := by unfold m; fun_prop
  have hp : Function.Periodic m turn := by intro t; simp [m,turn]
  have eval : (∫ t in (0:ℝ)..turn, m t) = -2*sin δ - (turn-2*δ)*cos δ := by
    have eq : m = fun s => gate δ s * cos s - gate δ s * cos δ := by
      funext s
      simp only [m,gate]
      split <;> simp <;> grind
    have hi := gate_int δ 0 turn
    rw [eq,intervalIntegral.integral_sub (hi.mul_continuousOn continuous_cos.continuousOn)
      (hi.mul_const _),intervalIntegral.integral_mul_const,project_gate hl hr]
    exact congrArg (fun z => -2*sin δ - z*cos δ) (gate_length hl hr)
  have hc := hu.integrable.mul_continuousOn (g := fun t => cos (n*t)) (by fun_prop)
  have hs := hu.integrable.mul_continuousOn (g := fun t => sin (n*t)) (by fun_prop)
  have h := intervalIntegral.integral_mono_on two_pi_pos.le
    (f := fun t => m (n*t+φ)) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (((hc.mul_const (cos φ)).sub (hs.mul_const (sin φ))).sub (hu.integrable.mul_const (cos δ)))
  have cmp := h (by
    intro t ht
    obtain ⟨lo,hi⟩ := hu.bounded t ht
    change min (cos (n*t+φ) - cos δ) 0 ≤ _
    rw [cos_add]
    rcases le_total (cos (n*t)*cos φ - sin (n*t)*sin φ) (cos δ) with h₁|h₁
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith))
  rw [average hp (hmc.intervalIntegrable _ _) hn φ,eval,
    intervalIntegral.integral_sub ((hc.mul_const _).sub (hs.mul_const _)) (hu.integrable.mul_const _),
    intervalIntegral.integral_sub (hc.mul_const _) (hs.mul_const _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const] at cmp
  unfold C S cInt sInt
  unfold distance at hd
  rw [hd] at cmp
  linarith only [cmp]

/-- Squared relative amplitude at the end of the experiment. -/
def residual (u : ℝ → ℝ) (n : ℕ) := (C u n)^2 + (S u n)^2

theorem physical_residual (hu : IntegrableSpeed u) {x y : ℝ → ℝ} (h : Solution u n x y) :
    (x turn)^2 + (y turn)^2 = residual u n := by
  rw [(readings hu h).1,(readings hu h).2,neg_sq,residual]

/-- Every velocity history has the same upper bound at every integer mode,
even if it is allowed to excite all other modes. -/
theorem largest (hn : 0 < n) (hu : Command T u) (hd : distance u = D)
    (hl : 0 ≤ D) (hr : D ≤ turn) :
    residual u n ≤ (2*sin (D/2))^2 := by
  let z : ℂ := ⟨-C u n,S u n⟩
  have hc : ‖z‖ * cos z.arg = -C u n := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin z.arg = S u n := Complex.norm_mul_sin_arg z
  have h := projection hu hn (δ := π-D/2) (by unfold turn at hr; linarith)
    (by linarith) (by unfold turn at *; linarith) z.arg
  rw [sin_pi_sub] at h
  have hnorm : ‖z‖ ≤ 2*sin (D/2) := by
    have e : C u n * cos z.arg - S u n * sin z.arg = -‖z‖ := by
      linear_combination (cos z.arg)*hc + sin z.arg*hs - ‖z‖*sin_sq_add_cos_sq z.arg
    linarith
  have heq : residual u n = ‖z‖^2 := by
    unfold residual
    rw [← hs,show C u n = -(‖z‖ * cos z.arg) by linarith]
    linear_combination ‖z‖^2 * sin_sq_add_cos_sq z.arg
  exact heq.le.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm _)

/-- Taking the shortest possible time to cancel the first n−1 modes maximizes
excitation of mode n among *all* commands of that distance within one turn. -/
theorem next_mode (hn : 0 < n) (hl : 0 < D) (hr : D < turn)
    (hu : Command (turn - (turn-D)/n) u) (hq : Quiet n u) (hd : distance u = D) :
    residual u n = (2*sin (D/2))^2 := by
  let a := (turn-D)/n/2
  have ha : 0 < a := by unfold a; have := sub_pos.mpr hr; positivity
  have he : n*a = π-D/2 := by unfold a turn; field_simp
  have hp : n*a < π := by linarith
  have ht : Command (duration a) u := by
    rwa [show duration a = turn - (turn-D)/n by unfold duration a; ring]
  have hae := rigidity hn ha hp ht hq (by rw [hd,he]; unfold turn; ring)
  have hc : C u n = C (comb n (n*a)) n := by
    unfold C cInt
    apply intervalIntegral.integral_congr_ae
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with t ht' hm
    rw [uIoc_of_le two_pi_pos.le] at hm
    rw [ht' (Ioc_subset_Icc_self hm)]
  rw [comb_next hn (by positivity) hp.le, he, sin_pi_sub] at hc
  refine le_antisymm (largest hn hu hd hl.le hr.le) ?_
  unfold residual
  rw [hc]
  nlinarith [sq_nonneg (S u n)]

end SilentMove
