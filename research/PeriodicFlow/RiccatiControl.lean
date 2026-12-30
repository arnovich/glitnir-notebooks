import Mathlib.Analysis.ODE.ExistUnique
import PeriodicFlow.SobolevIntegral

/-!
For q = 1 - exp(-t), write D(q) exp(-t) for the growth and
E(q) exp(-2t) for the forcing. The integrating factor turns the
half-line question into a quadratic ODE on the half-open unit interval.
-/
noncomputable section
namespace PeriodicFlow
open Real Set Metric
open scoped NNReal

def riccatiControl (D E : ℝ → ℝ) (G : ℝ) : Prop :=
  ∃ Y : ℝ → ℝ, Y 0 = 0 ∧ ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt Y
      ((-1 + exp (-t) * D (1 - exp (-t))) * Y t + G * Y t ^ 2 +
        exp (-t) ^ 2 * E (1 - exp (-t))) (Ici 0) t

def riccatiPath (g f : ℝ → ℝ) : Prop :=
  ∃ x : ℝ → ℝ, x 0 = 0 ∧ ∀ q ∈ Ico (0 : ℝ) 1,
    HasDerivWithinAt x (g q * x q ^ 2 + f q) (Ico 0 1) q

variable {D E H g f : ℝ → ℝ} {G R : ℝ}

/-- No endpoint hypothesis on the transformed solution is needed. -/
theorem riccati_transform (hH : ∀ q ∈ Ico (0 : ℝ) 1, HasDerivWithinAt H (-D q) (Ico 0 1) q) :
    riccatiControl D E G ↔
      riccatiPath (fun q => G * exp (-H q)) (fun q => exp (H q) * E q) := by
  constructor
  · rintro ⟨Y,h₀,sol⟩
    let T := fun q : ℝ => -log (1-q)
    have maps : MapsTo T (Ico 0 1) (Ici 0) := by
      intro q hq
      exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hq.2.le) (sub_le_self _ hq.1))
    refine ⟨fun q => exp (H q) * Y (T q) / (1-q), by simp [T,h₀], ?_⟩
    intro q hq
    have pos := sub_pos.mpr hq.2
    have dz := ((hasDerivAt_id' q).const_sub (1:ℝ))
    have dt : HasDerivAt T (1 / (1-q)) q :=
      ((dz.log pos.ne').neg).congr_deriv (by ring)
    have w := (sol (T q) (maps hq)).comp q dt.hasDerivWithinAt maps
    rw [show exp (-T q) = 1-q by unfold T; rw [neg_neg,exp_log pos],
      sub_sub_cancel] at w
    refine (((hH q hq).exp.mul w).div dz.hasDerivWithinAt pos.ne').congr_deriv ?_
    simp only [Function.comp_apply,Pi.mul_apply,exp_neg]
    field_simp
    ring
  · rintro ⟨x,h₀,sol⟩
    let Q := fun t : ℝ => 1-exp (-t)
    have maps : MapsTo Q (Ici 0) (Ico 0 1) := by
      intro t ht
      exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
        sub_lt_self _ (exp_pos _)⟩
    refine ⟨fun t => exp (-t) * exp (-H (Q t)) * x (Q t), by simp [Q,h₀], ?_⟩
    intro t ht
    have dz := (hasDerivAt_id' t).neg.exp
    have dq : HasDerivAt Q (exp (-t)) t := (dz.const_sub 1).congr_deriv (by simp)
    have dh := (hH (Q t) (maps ht)).comp t dq.hasDerivWithinAt maps
    have dx := (sol (Q t) (maps ht)).comp t dq.hasDerivWithinAt maps
    refine ((dz.hasDerivWithinAt.mul dh.neg.exp).mul dx).congr_deriv ?_
    simp only [Q,Function.comp_apply,Pi.mul_apply,Pi.neg_apply]
    rw [exp_neg (H _)]
    field_simp
    ring

/-- Picard's theorem constructs the full nonlinear solution if the forcing
and quadratic drift fit inside the same ball through q = 1. -/
theorem riccati_path_small (hg : ContinuousOn g (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (hG : 0 ≤ G) (hR : 0 ≤ R) (cap : ∀ q ∈ Icc (0:ℝ) 1, |g q| ≤ G)
    (small : ∀ q ∈ Icc (0:ℝ) 1, G*R^2 + |f q| ≤ R) : riccatiPath g f := by
  let F := fun q x => g q * x ^ 2 + f q
  let r : ℝ≥0 := ⟨R,hR⟩
  let k : ℝ≥0 := ⟨G*(R+R), by positivity⟩
  let t₀ : Icc (0:ℝ) 1 := ⟨0,left_mem_Icc.mpr zero_le_one⟩
  have ball (x : ℝ) (hx : x ∈ closedBall (0:ℝ) r) : |x| ≤ R := by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at hx
    exact hx
  have pic : IsPicardLindelof F t₀ 0 r 0 r k := by
    constructor
    · intro q hq
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [Real.dist_eq,Real.dist_eq]
      change |g q*x^2 + f q - (g q*y^2 + f q)| ≤ G*(R+R)*|x-y|
      rw [add_sub_add_right_eq_sub, ← mul_sub, sq_sub_sq, ← mul_assoc, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (cap q hq) ((abs_add_le x y).trans
          (add_le_add (ball _ hx) (ball _ hy))) (abs_nonneg _) hG) (abs_nonneg _)
    · exact fun x _ => (hg.mul continuousOn_const).add hf
    · intro q hq x hx
      rw [Real.norm_eq_abs]
      refine (abs_add_le (g q * x^2) (f q)).trans
        ((add_le_add_left ?_ _).trans (small q hq))
      rw [abs_mul, abs_pow]
      exact mul_le_mul (cap q hq) (pow_le_pow_left₀ (abs_nonneg x) (ball _ hx) 2)
        (sq_nonneg _) hG
    · simp [t₀]
  obtain ⟨x,h₀,dx⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x,h₀,fun q hq => (dx q (Ico_subset_Icc_self hq)).mono Ico_subset_Icc_self⟩

end PeriodicFlow
