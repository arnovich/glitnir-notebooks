import PeriodicFlow.DrivenBudget
import PeriodicFlow.SupportPolynomial

/-! The quadratic response B is driven by the heat evolution of A. The
remaining defect is exactly their mixed interaction on the full lattice. -/
noncomputable section
namespace PeriodicFlow
open MeasureTheory

def drivenPath (A B : Spectrum) (t : ℝ) :=
  Real.exp (-t) • A + (t * Real.exp (-2*t)) • B

def drivenSource (B : Spectrum) (t : ℝ) := Real.exp (-2*t) • B

def drivenCross (A B : Spectrum) :=
  (-Complex.I) • (bilinear refDirection (velocity frequency A) (velocity frequency B) +
    bilinear refDirection (velocity frequency B) (velocity frequency A))

variable {S : Finset RefGrid} {A B : Spectrum} {m n l x : ℝ}

theorem driven_trial (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (la : supportLap A = A) (lb : supportLap B = (2:ℝ) • B) :
    FiniteTrial S (drivenPath A B) (drivenSource B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t k hk
    simp [drivenPath, sa k hk, sb k hk]
  · intro t k hk
    simp [drivenSource, sb k hk]
  · intro k
    simp only [drivenPath, Pi.add_apply, Pi.smul_apply]
    fun_prop
  · intro k
    simp only [drivenSource, Pi.smul_apply]
    fun_prop
  intro k t
  have ha : frequency k ^ 2 • A k = A k := congrFun la k
  have hb : frequency k ^ 2 • B k = (2:ℝ) • B k := congrFun lb k
  have d := hasDerivAt_id' t
  have first := d.neg.exp.smul_const (A k)
  have last := (d.mul (d.const_mul (-2)).exp).smul_const (B k)
  simp only [drivenPath, drivenSource, Pi.add_apply, Pi.smul_apply, smul_add,
    smul_comm (frequency k ^ 2) (Real.exp (-t)),
    smul_comm (frequency k ^ 2) (t * Real.exp (-2*t)), ha, hb]
  convert first.add last using 1
  simp only [Pi.neg_apply]
  module

theorem scale_first (v w : Spectrum) (a : ℝ) :
    bilinear refDirection (a • v) w = a • bilinear refDirection v w := by
  funext k
  rw [bilinear, Pi.smul_apply, bilinear, ← tsum_const_smul'']
  apply tsum_congr
  intro p
  by_cases hk : k = 0
  · simp [weightedPair, hk]
  simp only [weightedPair, hk, ↓reduceIte, Pi.smul_apply, leray, ← Complex.coe_smul,
    inner_smul_right, mul_smul, smul_add, smul_sub]
  module

theorem scale_last (v w : Spectrum) (a : ℝ) :
    bilinear refDirection v (a • w) = a • bilinear refDirection v w := by
  rw [dual_bilinear_comm, scale_first, dual_bilinear_comm w v]

theorem mixed_flux {v w : Spectrum} (hv : Summable fun k => ‖v k‖)
    (hw : Summable fun k => ‖w k‖) (a b : ℝ) :
    flux refDirection (a • v + b • w) = (a^2) • flux refDirection v +
      (a*b) • ((-Complex.I) • (bilinear refDirection v w + bilinear refDirection w v)) +
      (b^2) • flux refDirection w := by
  have sa : Summable fun k => ‖(a • v) k‖ := by
    simpa only [Pi.smul_apply, norm_smul] using hv.mul_left ‖a‖
  have sb : Summable fun k => ‖(b • w) k‖ := by
    simpa only [Pi.smul_apply, norm_smul] using hw.mul_left ‖b‖
  funext k
  simp only [flux, bilinear_add_left _ _ _ _ ref_direction_unit sa sb (mass_add _ _ sa sb).1,
    bilinear_add_right _ _ _ _ ref_direction_unit sa sa sb,
    bilinear_add_right _ _ _ _ ref_direction_unit sb sa sb,
    scale_first, scale_last, Pi.add_apply, Pi.smul_apply, smul_add, sq, mul_smul,
    smul_comm (-Complex.I) a, smul_comm (-Complex.I) b, smul_comm b a]
  abel

theorem velocity_series (sa : ∀ k ∉ S, A k = 0) :
    Summable fun k => ‖velocity frequency A k‖ := by
  refine summable_of_ne_finset_zero (s := S) ?_
  intro k hk
  rw [velocity, sa k hk, smul_zero, norm_zero]

theorem driven_velocity (A B : Spectrum) (t : ℝ) :
    velocity frequency (drivenPath A B t) = Real.exp (-t) • velocity frequency A +
      (t * Real.exp (-2*t)) • velocity frequency B := by
  funext k
  simp only [drivenPath, velocity, Pi.add_apply, Pi.smul_apply, smul_add,
    smul_comm (frequency k) (Real.exp (-t)),
    smul_comm (frequency k) (t * Real.exp (-2*t))]

theorem driven_defect (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (ab : flux refDirection (velocity frequency A) = B)
    (bb : flux refDirection (velocity frequency B) = 0) (t : ℝ) :
    residualDefect (drivenPath A B t) (drivenSource B t) =
      (t * Real.exp (-3*t)) • drivenCross A B := by
  have e2 : Real.exp (-t)^2 = Real.exp (-2*t) := by
    rw [sq, ← Real.exp_add, show -t + -t = -2*t by ring]
  have e3 : Real.exp (-t) * (t * Real.exp (-2*t)) = t * Real.exp (-3*t) := by
    rw [mul_left_comm, ← Real.exp_add, show -t + -2*t = -3*t by ring]
  rw [residualDefect, driven_velocity, mixed_flux (velocity_series sa) (velocity_series sb),
    ab, bb, e2, e3, smul_zero, add_zero, drivenSource, add_sub_cancel_left]
  rfl

theorem mass_scale (v : Spectrum) {t : ℝ} (ht : 0 ≤ t) :
    mass (t • v) = t * mass v := by
  simp only [mass, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht, tsum_mul_left]

theorem driven_size (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (ma : mass (velocity frequency A) ≤ m) (mb : mass (velocity frequency B) ≤ n)
    (t : ℝ) (ht : 0 ≤ t) :
    mass (velocity frequency (drivenPath A B t)) ≤
      m * Real.exp (-t) + n * (t * Real.exp (-2*t)) := by
  let a := Real.exp (-t)
  let b := t * Real.exp (-2*t)
  have va : Summable fun k => ‖(a • velocity frequency A) k‖ := by
    simpa only [Pi.smul_apply, norm_smul] using (velocity_series sa).mul_left ‖a‖
  have vb : Summable fun k => ‖(b • velocity frequency B) k‖ := by
    simpa only [Pi.smul_apply, norm_smul] using (velocity_series sb).mul_left ‖b‖
  rw [driven_velocity]
  refine (mass_add _ _ va vb).2.trans ?_
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hb : 0 ≤ b := mul_nonneg ht (Real.exp_pos _).le
  rw [mass_scale _ ha, mass_scale _ hb, mul_comm a, mul_comm b]
  exact add_le_add (mul_le_mul_of_nonneg_right ma ha) (mul_le_mul_of_nonneg_right mb hb)

private theorem trial_driven_cost (trial : FiniteTrial S (drivenPath A B) (drivenSource B))
    (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (ma : mass (velocity frequency A) ≤ m) (mb : mass (velocity frequency B) ≤ n)
    (t : ℝ) (ht : 0 ≤ t) :
    trialCost S (drivenPath A B) t ≤ m^2/4 + m*n/9 + n^2/64 := by
  rw [trial.cost_eq]
  have ci := (((trial.path t).vel.total.pow 2).div_const 2).intervalIntegrable_of_Icc
    (μ := volume) ht
  have cs : Continuous (fun s => (m * Real.exp (-s) + n * (s * Real.exp (-2*s))) ^ 2 / 2) :=
    by fun_prop
  refine le_trans ?_ (driven_cost ((mass_nonneg _).trans ma) ((mass_nonneg _).trans mb) ht)
  exact intervalIntegral.integral_mono_on ht ci (cs.intervalIntegrable _ _) fun s hs =>
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mass_nonneg _) (driven_size sa sb ma mb s hs.1) 2) (by norm_num)

private theorem trial_driven_loss (trial : FiniteTrial S (drivenPath A B) (drivenSource B))
    (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (ab : flux refDirection (velocity frequency A) = B)
    (bb : flux refDirection (velocity frequency B) = 0)
    (cross : mass (drivenCross A B) ≤ l)
    (t : ℝ) (ht : 0 ≤ t) :
    trialLoss S (drivenPath A B) (drivenSource B) t ≤ l/9 := by
  rw [trial.loss_eq]
  have ci := (trial.path t).residual.total.intervalIntegrable_of_Icc (μ := volume) ht
  have cs : Continuous (fun s => s * Real.exp (-3*s) * l) := by fun_prop
  refine le_trans ?_ (driven_loss ((mass_nonneg _).trans cross) ht)
  refine intervalIntegral.integral_mono_on ht ci (cs.intervalIntegrable _ _) ?_
  intro s hs
  have pos := mul_nonneg hs.1 (Real.exp_pos (-3*s)).le
  rw [driven_defect sa sb ab bb, mass_scale _ pos]
  exact mul_le_mul_of_nonneg_left cross pos

end PeriodicFlow
