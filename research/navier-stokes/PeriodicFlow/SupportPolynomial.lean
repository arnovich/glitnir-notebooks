import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PeriodicFlow.SupportTrace

/-! Polynomial residuals and finite bounds for a projected Euler frame.
The cost uses the larger endpoint velocity mass. The loss integrates the
norm bound for each of the three exact polynomial coefficients. -/
noncomputable section
namespace PeriodicFlow
open MeasureTheory Set

def supportLap (a : Spectrum) : Spectrum := fun k => (frequency k ^ 2) • a k

def supportE0 (S : Finset RefGrid) (a : Spectrum) : Spectrum :=
  flux refDirection (velocity frequency a) - (supportSlope S a + supportLap a)

def supportE1 (S : Finset RefGrid) (a : Spectrum) : Spectrum :=
  let v := velocity frequency a
  let w := velocity frequency (supportSlope S a)
  (-Complex.I) • (bilinear refDirection v w + bilinear refDirection w v) -
    supportLap (supportSlope S a)

def supportE2 (S : Finset RefGrid) (a : Spectrum) : Spectrum :=
  flux refDirection (velocity frequency (supportSlope S a))

variable {S : Finset RefGrid} {a b : Spectrum} {h : ℝ}

theorem finite_pair_eval (ha : ∀ k ∉ S, a k = 0) (b : Spectrum) (k : RefGrid) :
    bilinear refDirection (velocity frequency a) (velocity frequency b) k =
      ∑ p ∈ S, weightedPair refDirection (velocity frequency a) (velocity frequency b) k p := by
  apply tsum_eq_sum
  intro p hp
  simp [weightedPair, velocity, ha p hp, leray]

private theorem pair_zero (ha : ∀ k ∉ S, a k = 0) (hb : ∀ k ∉ S, b k = 0)
    (k : RefGrid) (hk : k ∉ sumSupport S) :
    bilinear refDirection (velocity frequency a) (velocity frequency b) k = 0 := by
  rw [finite_pair_eval ha]
  refine Finset.sum_eq_zero fun p hp => ?_
  have miss : k - p ∉ S := by
    intro ht
    apply hk
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨(p, k - p), Finset.mem_product.mpr ⟨hp, ht⟩, add_sub_cancel _ _⟩))
  simp [weightedPair, velocity, hb _ miss, leray]

private theorem slope_zero (S : Finset RefGrid) (a : Spectrum) :
    ∀ k ∉ S, supportSlope S a k = 0 :=
  fun _ hk => ite_eq_right hk

theorem support_coeff_zero (ha : ∀ k ∉ S, a k = 0) (k : RefGrid) (hk : k ∉ sumSupport S) :
    supportE0 S a k = 0 ∧ supportE1 S a k = 0 ∧ supportE2 S a k = 0 := by
  have outside : k ∉ S := fun h => hk (Finset.mem_union.mpr (Or.inl h))
  have hb := slope_zero S a
  simp only [supportE0, supportE1, supportE2, supportLap, flux, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, pair_zero ha ha k hk, pair_zero ha hb k hk, pair_zero hb ha k hk,
    pair_zero hb hb k hk, ha k outside, hb k outside, smul_zero, add_zero, sub_zero, and_self]

private theorem scale_left (v w : Spectrum) (t : ℝ) :
    bilinear refDirection (t • v) w = t • bilinear refDirection v w := by
  funext k
  rw [bilinear, Pi.smul_apply, bilinear, ← tsum_const_smul'']
  apply tsum_congr
  intro p
  by_cases hk : k = 0
  · simp [weightedPair, hk]
  simp only [weightedPair, hk, ↓reduceIte, Pi.smul_apply, leray, ← Complex.coe_smul,
    inner_smul_right, mul_smul, smul_add, smul_sub]
  module

private theorem scale_right (v w : Spectrum) (t : ℝ) :
    bilinear refDirection v (t • w) = t • bilinear refDirection v w := by
  rw [dual_bilinear_comm, scale_left, dual_bilinear_comm w v]

private theorem flux_polynomial (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) (t : ℝ) :
    flux refDirection (a + t • b) = flux refDirection a +
      t • ((-Complex.I) • (bilinear refDirection a b + bilinear refDirection b a)) +
      (t ^ 2) • flux refDirection b := by
  have htb : Summable fun k => ‖(t • b) k‖ := by
    simpa only [Pi.smul_apply, norm_smul] using hb.mul_left ‖t‖
  funext k
  simp only [flux, bilinear_add_left _ _ _ _ ref_direction_unit ha htb (mass_add _ _ ha htb).1,
    bilinear_add_right _ _ _ _ ref_direction_unit ha ha htb,
    bilinear_add_right _ _ _ _ ref_direction_unit htb ha htb,
    scale_left, scale_right, Pi.add_apply, Pi.smul_apply, smul_add, sq, mul_smul]
  simp only [smul_comm (-Complex.I) t]
  abel

theorem support_polynomial (ha : ∀ k ∉ S, a k = 0) (t : ℝ) :
    residualDefect (supportLine S a t) (supportForcing S a t) =
      supportE0 S a + t • supportE1 S a + (t ^ 2) • supportE2 S a := by
  have series (v : Spectrum) (hv : ∀ k ∉ S, v k = 0) :
      Summable fun k => ‖velocity frequency v k‖ := by
    apply summable_of_ne_finset_zero (s := S)
    intro k hk
    rw [velocity, hv _ hk, smul_zero, norm_zero]
  have line : velocity frequency (supportLine S a t) =
      velocity frequency a + t • velocity frequency (supportSlope S a) := by
    funext k
    simp only [supportLine, support_project_eq ha, velocity, Pi.add_apply, Pi.smul_apply,
      smul_add, smul_comm (frequency k) t]
  rw [residualDefect, line, flux_polynomial (series _ ha) (series _ (slope_zero S a))]
  funext k
  simp only [supportE0, supportE1, supportE2, supportForcing, supportLap, supportLine,
    support_project_eq ha, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, smul_add,
    smul_comm (frequency k ^ 2) t]
  abel

theorem support_coeff_sums (ha : ∀ k ∉ S, a k = 0) :
    mass (supportE0 S a) = (∑ k ∈ sumSupport S, ‖supportE0 S a k‖) ∧
    mass (supportE1 S a) = (∑ k ∈ sumSupport S, ‖supportE1 S a k‖) ∧
    mass (supportE2 S a) = (∑ k ∈ sumSupport S, ‖supportE2 S a k‖) := by
  refine ⟨tsum_eq_sum ?_, tsum_eq_sum ?_, tsum_eq_sum ?_⟩
  · intro k hk
    rw [(support_coeff_zero ha k hk).1, norm_zero]
  · intro k hk
    rw [(support_coeff_zero ha k hk).2.1, norm_zero]
  intro k hk
  rw [(support_coeff_zero ha k hk).2.2, norm_zero]

theorem support_point_loss (ha : ∀ k ∉ S, a k = 0) {t : ℝ} (ht : 0 ≤ t) :
    mass (residualDefect (supportLine S a t) (supportForcing S a t)) ≤
      mass (supportE0 S a) + t * mass (supportE1 S a) + t^2 * mass (supportE2 S a) := by
  obtain ⟨e0, e1, e2⟩ := support_coeff_sums ha
  rw [(support_trial ha).defect, support_polynomial ha, e0, e1, e2, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) ?_)
  · rw [norm_smul, Real.norm_of_nonneg ht]
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]

theorem support_loss (ha : ∀ k ∉ S, a k = 0) (hh : 0 ≤ h) :
    trialLoss S (supportLine S a) (supportForcing S a) h ≤
      h * mass (supportE0 S a) + h^2/2 * mass (supportE1 S a) + h^3/3 * mass (supportE2 S a) := by
  have trial := support_trial ha
  rw [trial.loss_eq]
  have lhs := (trial.path h).residual.total.intervalIntegrable_of_Icc (μ := volume) hh
  have c := intervalIntegrable_const (μ := volume) (a := (0:ℝ)) (b := h) (c := mass (supportE0 S a))
  have l : Continuous (fun t : ℝ => t * mass (supportE1 S a)) := by fun_prop
  have q : Continuous (fun t : ℝ => t^2 * mass (supportE2 S a)) := by fun_prop
  have il := l.intervalIntegrable (μ := volume) 0 h
  have iq := q.intervalIntegrable (μ := volume) 0 h
  refine (intervalIntegral.integral_mono_on hh lhs ((c.add il).add iq)
    (fun _ ht => support_point_loss ha ht.1)).trans_eq ?_
  rw [intervalIntegral.integral_add (c.add il) iq, intervalIntegral.integral_add c il,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_id, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

private theorem weight_interpolation {t : ℝ} (ht : t ∈ Icc (0:ℝ) h) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r * h = t := by
  rcases (ht.1.trans ht.2).eq_or_lt with hz | pos
  · have eq := ht.1.antisymm (ht.2.trans_eq hz.symm)
    exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul, eq]⟩
  exact ⟨t / h, div_nonneg ht.1 pos.le, (div_le_one pos).mpr ht.2, div_mul_cancel₀ _ pos.ne'⟩

/-- The Fourier velocity is affine in time. Its mass is bounded by the
larger endpoint mass, even when individual modes peak at different ends. -/
theorem support_point_cost (ha : ∀ k ∉ S, a k = 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) h) :
    mass (velocity frequency (supportLine S a t)) ≤ max (mass (velocity frequency a))
      (mass (velocity frequency (supportStep S h a))) := by
  obtain ⟨r, hr, hr1, he⟩ := weight_interpolation ht
  have trial := support_trial ha
  have zero := trial.size 0
  have last := trial.size h
  rw [support_start ha] at zero
  rw [support_endpoint] at last
  have line (k : RefGrid) : velocity frequency (supportLine S a t) k =
      (1-r) • velocity frequency a k +
        r • velocity frequency (supportStep S h a) k := by
    rw [← support_endpoint, ← he]
    simp only [velocity, supportLine, support_project_eq ha, Pi.add_apply, Pi.smul_apply]
    module
  refine le_trans (b := (1-r) * mass (velocity frequency a) +
    r * mass (velocity frequency (supportStep S h a))) ?_ ?_
  · rw [trial.size, zero, last, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [line]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1), Real.norm_of_nonneg hr]
  let major := max (mass (velocity frequency a)) (mass (velocity frequency (supportStep S h a)))
  have left : mass (velocity frequency a) ≤ major := le_max_left _ _
  have right : mass (velocity frequency (supportStep S h a)) ≤ major := le_max_right _ _
  refine (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hr1))
    (mul_le_mul_of_nonneg_left right hr)).trans_eq ?_
  unfold major
  ring

theorem support_cost (ha : ∀ k ∉ S, a k = 0) (hh : 0 ≤ h) :
    trialCost S (supportLine S a) h ≤ h * max (mass (velocity frequency a))
      (mass (velocity frequency (supportStep S h a))) ^ 2 / 2 := by
  let M := max (mass (velocity frequency a)) (mass (velocity frequency (supportStep S h a)))
  have trial := support_trial ha
  rw [trial.cost_eq]
  have ci := (((trial.path h).vel.total.pow 2).div_const 2).intervalIntegrable_of_Icc
    (μ := volume) hh
  refine (intervalIntegral.integral_mono_on hh ci (intervalIntegrable_const (c := M^2 / 2))
    (fun s hs => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mass_nonneg _) (support_point_cost ha hs) 2) (by norm_num))).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_div_assoc]

/-- Exact finite calculations, or upper bounds on them, supply the
hypotheses of the multistep continuation theorem without time integrals. -/
theorem SupportFrame.of_polynomial {x y C D : ℝ}
    (ha : ∀ k ∉ S, a k = 0) (hh : 0 ≤ h) (step : supportStep S h a = b)
    (cost : h * max (mass (velocity frequency a)) (mass (velocity frequency b)) ^ 2 / 2 ≤ C)
    (loss : h * mass (supportE0 S a) + h^2/2 * mass (supportE1 S a) +
      h^3/3 * mass (supportE2 S a) ≤ D)
    (advance : (x+D) * Real.exp C ≤ y) (small : y < 1) :
    SupportFrame S h a b x y C D := by
  refine ⟨ha, step, (support_cost ha hh).trans ?_, (support_loss ha hh).trans loss,
    advance, small⟩
  rwa [step]

end PeriodicFlow
