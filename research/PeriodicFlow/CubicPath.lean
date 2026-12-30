import PeriodicFlow.DrivenPath

/-! A freely chosen third coefficient P can cancel part of the mixed flux.
Its Laplacian need not be resonant. The residual retains both the mismatch
and any cross interaction of A with P, including modes outside S. -/
noncomputable section
namespace PeriodicFlow

def cubicPath (A B P : Spectrum) (t : ℝ) :=
  drivenPath A B t + (t^2 * Real.exp (-3*t)) • P

def cubicSource (B P : Spectrum) (t : ℝ) :=
  drivenSource B t + (2*t * Real.exp (-3*t)) • P +
    (t^2 * Real.exp (-3*t)) • (supportLap P - (3:ℝ) • P)

variable {S : Finset RefGrid} {A B P : Spectrum} {m n p l d e : ℝ}

theorem cubic_trial (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (sp : ∀ k ∉ S, P k = 0) (la : supportLap A = A) (lb : supportLap B = (2:ℝ) • B) :
    FiniteTrial S (cubicPath A B P) (cubicSource B P) := by
  have trial := driven_trial sa sb la lb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t k hk
    simp [cubicPath, trial.support t k hk, sp k hk]
  · intro t k hk
    simp [cubicSource, supportLap, trial.source t k hk, sp k hk]
  · intro k
    simp only [cubicPath, Pi.add_apply, Pi.smul_apply]
    exact (trial.continuous k).add (by fun_prop)
  · intro k
    simp only [cubicSource, Pi.add_apply, Pi.smul_apply]
    exact ((trial.forcing k).add (by fun_prop)).add (by fun_prop)
  intro k t
  have dt := hasDerivAt_id' t
  have extra := ((dt.pow 2).mul (dt.const_mul (-3)).exp).smul_const (P k)
  simp only [cubicPath, cubicSource, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, supportLap]
  convert (trial.eqn k t).add extra using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  module

private theorem cubic_velocity (A B P : Spectrum) (t : ℝ) :
    velocity frequency (cubicPath A B P t) = velocity frequency (drivenPath A B t) +
      (t^2 * Real.exp (-3*t)) • velocity frequency P := by
  funext k
  simp only [cubicPath, velocity, Pi.add_apply, Pi.smul_apply, smul_add,
    smul_comm (frequency k) (t^2 * Real.exp (-3*t))]

private theorem driven_off (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0) (t : ℝ) :
    ∀ k ∉ S, drivenPath A B t k = 0 := by
  intro k hk
  simp [drivenPath, sa k hk, sb k hk]

private theorem scaled_series {v : Spectrum} (hv : Summable fun k => ‖v k‖) (a : ℝ) :
    Summable fun k => ‖(a • v) k‖ := by
  simpa only [Pi.smul_apply, norm_smul] using hv.mul_left ‖a‖

theorem cubic_size (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (sp : ∀ k ∉ S, P k = 0)
    (ma : mass (velocity frequency A) ≤ m) (mb : mass (velocity frequency B) ≤ n)
    (mp : mass (velocity frequency P) ≤ p) (t : ℝ) (ht : 0 ≤ t) :
    mass (velocity frequency (cubicPath A B P t)) ≤
      m * Real.exp (-t) + n * (t * Real.exp (-2*t)) + p * (t^2 * Real.exp (-3*t)) := by
  rw [cubic_velocity]
  have pos := mul_nonneg (sq_nonneg t) (Real.exp_pos (-3*t)).le
  refine (mass_add _ _ (velocity_series (driven_off sa sb t))
    (scaled_series (velocity_series sp) _)).2.trans (add_le_add (driven_size sa sb ma mb t ht) ?_)
  rw [mass_scale _ pos, mul_comm p]
  exact mul_le_mul_of_nonneg_left mp pos

private theorem driven_cross_path (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (sp : ∀ k ∉ S, P k = 0) (bp : drivenCross B P = 0) (t : ℝ) :
    drivenCross (drivenPath A B t) P = Real.exp (-t) • drivenCross A P := by
  have va := scaled_series (velocity_series sa) (Real.exp (-t))
  have vb := scaled_series (velocity_series sb) (t * Real.exp (-2*t))
  have vp := velocity_series sp
  have split : drivenCross (drivenPath A B t) P = Real.exp (-t) • drivenCross A P +
      (t * Real.exp (-2*t)) • drivenCross B P := by
    unfold drivenCross
    rw [driven_velocity, bilinear_add_left _ _ _ _ ref_direction_unit va vb vp,
      bilinear_add_right _ _ _ _ ref_direction_unit vp va vb]
    simp only [scale_first, scale_last, smul_add, smul_comm (-Complex.I) (Real.exp (-t)),
      smul_comm (-Complex.I) (t * Real.exp (-2*t))]
    abel
  rw [split, bp, smul_zero, add_zero]

theorem cubic_defect (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (sp : ∀ k ∉ S, P k = 0)
    (ab : flux refDirection (velocity frequency A) = B)
    (bb : flux refDirection (velocity frequency B) = 0)
    (pp : flux refDirection (velocity frequency P) = 0)
    (bp : drivenCross B P = 0) (t : ℝ) :
    residualDefect (cubicPath A B P t) (cubicSource B P t) =
      (t * Real.exp (-3*t)) • (drivenCross A B - (2:ℝ) • P) -
      (t^2 * Real.exp (-3*t)) • (supportLap P - (3:ℝ) • P) +
      (t^2 * Real.exp (-4*t)) • drivenCross A P := by
  have mix := mixed_flux (velocity_series (driven_off sa sb t)) (velocity_series sp)
    1 (t^2 * Real.exp (-3*t))
  rw [one_smul, one_pow, one_smul, one_mul, pp, smul_zero, add_zero] at mix
  have earlier := driven_defect sa sb ab bb t
  rw [residualDefect] at earlier
  have e4 : t^2 * Real.exp (-3*t) * Real.exp (-t) = t^2 * Real.exp (-4*t) := by
    rw [mul_assoc, ← Real.exp_add, show -3*t + -t = -4*t by ring]
  rw [residualDefect, cubic_velocity, mix, cubicSource]
  change flux refDirection _ + _ • drivenCross (drivenPath A B t) P - _ = _
  rw [driven_cross_path sa sb sp bp, ← mul_smul, e4,
    sub_eq_iff_eq_add.mp earlier, show 2*t * Real.exp (-3*t) = t * Real.exp (-3*t) * 2 by ring,
    mul_smul (t * Real.exp (-3*t)) (2:ℝ), smul_sub (t * Real.exp (-3*t))]
  exact (show ∀ x y z u v : Spectrum, x + y + z - (y + u + v) = x - u - v + z
    by intros; abel) _ _ _ _ _

private theorem pair_series {v w : Spectrum} (hv : Summable fun k => ‖v k‖)
    (hw : Summable fun k => ‖w k‖) : Summable fun k => ‖bilinear refDirection v w k‖ := by
  unfold bilinear
  exact (convolution_bound refDirection v w ref_direction_unit hv hw).2.1

private theorem cross_series (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0) :
    Summable fun k => ‖drivenCross A B k‖ := by
  have va := velocity_series sa
  have vb := velocity_series sb
  simp only [drivenCross, Pi.smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (mass_add _ _ (pair_series va vb) (pair_series vb va)).1

private theorem series_sub {v w : Spectrum} (hv : Summable fun k => ‖v k‖)
    (hw : Summable fun k => ‖w k‖) :
    (Summable fun k => ‖(v - w) k‖) ∧ mass (v - w) ≤ mass v + mass w := by
  have neg : Summable fun k => ‖(-w) k‖ := by simpa using hw
  simpa [sub_eq_add_neg, mass] using mass_add v (-w) hv neg

theorem cubic_loss (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0)
    (sp : ∀ k ∉ S, P k = 0)
    (ab : flux refDirection (velocity frequency A) = B)
    (bb : flux refDirection (velocity frequency B) = 0)
    (pp : flux refDirection (velocity frequency P) = 0)
    (bp : drivenCross B P = 0)
    (hl : mass (drivenCross A B - (2:ℝ) • P) ≤ l)
    (hd : mass (supportLap P - (3:ℝ) • P) ≤ d)
    (he : mass (drivenCross A P) ≤ e) (t : ℝ) (ht : 0 ≤ t) :
    mass (residualDefect (cubicPath A B P t) (cubicSource B P t)) ≤
      t * Real.exp (-3*t) * l + t^2 * Real.exp (-3*t) * d + t^2 * Real.exp (-4*t) * e := by
  have hp : Summable fun k => ‖P k‖ :=
    summable_of_ne_finset_zero (s := S) fun k hk => by rw [sp k hk, norm_zero]
  have lap : Summable fun k => ‖supportLap P k‖ :=
    summable_of_ne_finset_zero (s := S) fun k hk => by simp [supportLap, sp k hk]
  have first := (series_sub (cross_series sa sb) (scaled_series hp 2)).1
  have second := (series_sub lap (scaled_series hp 3)).1
  have h1 := mul_nonneg ht (Real.exp_pos (-3*t)).le
  have h2 := mul_nonneg (sq_nonneg t) (Real.exp_pos (-3*t)).le
  have h3 := mul_nonneg (sq_nonneg t) (Real.exp_pos (-4*t)).le
  have both := series_sub (scaled_series first (t * Real.exp (-3*t)))
    (scaled_series second (t^2 * Real.exp (-3*t)))
  rw [cubic_defect sa sb sp ab bb pp bp]
  refine (mass_add _ _ both.1 (scaled_series (cross_series sa sp) _)).2.trans
    ((add_le_add both.2 le_rfl).trans ?_)
  rw [mass_scale _ h1, mass_scale _ h2, mass_scale _ h3]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl h1)
    (mul_le_mul_of_nonneg_left hd h2)) (mul_le_mul_of_nonneg_left he h3)

end PeriodicFlow
