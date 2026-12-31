import SilentMove.Arc
import SilentMove.Resonance

/-! # The next mode at a prescribed finishing time

Write A for half the unused arc at full speed and a for half the
mandatory idle interval. In the transition region na < A ≤ (n+1)a,
the cheapest command is the pullback of a single arc. Here we prove its
physical properties and compare its final position with every competitor.
-/

noncomputable section
namespace SilentMove
open Real MeasureTheory Set CircleGate

variable {n : ℕ} {a A : ℝ} {u : ℝ → ℝ}

def best (n : ℕ) (A a : ℝ) := pulse n (ratio n A a) A

theorem fits (h : Gap n A a) : Command (duration a) (best n A a) := by
  refine ⟨CircleGate.integrable h.pos h.abs_lt _,?_,?_⟩
  · intro t _
    rw [best,pulse_eq h.pos h.abs_lt]
    split <;> simp
  intro t ht hout
  by_contra he
  have hh := h.support ht he
  apply hout
  unfold duration turn
  constructor <;> linarith [hh.1,hh.2]

theorem best_distance (h : Gap n A a) : distance (best n A a) = turn - 2*A := by
  rw [distance,best,mean_eq h.pos h.abs_lt]
  exact gate_length h.large.le h.small.le

theorem best_C (h : Gap n A a) {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    C (best n A a) j = (if j = n then ratio n A a else 0) * (-2*sin A) := by
  change coef _ _ = _
  rw [best,cosine_eq hj hjn h.abs_lt]
  have he := comb_next (n := 1) (by decide) h.large.le h.small.le
  simp only [C,cInt,comb,gate,Nat.cast_one,one_mul] at he
  rw [he]

theorem best_quiet (h : Gap n A a) : Quiet n (best n A a) := by
  apply (quiet_iff (fits h).integrable).mpr
  intro j hj hjn
  exact ⟨by rw [best_C h hj hjn.le]; simp [hjn.ne],sine_zero h.pos h.abs_lt A j⟩

def priceAt (n : ℕ) (A a b t : ℝ) :=
  weight (n+1) a t + 2*b*weight n a t + b^2*weight (n-1) a t - 2*b*cos A*sin a

theorem priceAt_cont (n : ℕ) (A a b : ℝ) : Continuous (priceAt n A a b) := by
  unfold priceAt
  exact (((continuous_weight _ _).add (continuous_const.mul (continuous_weight _ _))).add
    (continuous_const.mul (continuous_weight _ _))).sub continuous_const

theorem sign_rule (h : Gap n A a) (t : ℝ) :
    (cos a-cos t) * priceAt n A a (ratio n A a) t =
      sin a * score n (ratio n A a) A t := by
  have ident (k : ℕ) : (cos a-cos t)*weight k a t = sin a*(cos (k*a)-cos (k*t)) := by
    rcases k with _|k
    · simp [weight]
    exact factor (Nat.succ_pos k) a t
  have he := h.edge
  unfold score den at he ⊢
  unfold priceAt
  linear_combination ident (n+1) + (2*ratio n A a)*ident n +
    (ratio n A a)^2*ident (n-1) - sin a*he

theorem leading (hn : 0 < n) (hu : IntegrableSpeed u) (hq : Quiet n u) (a : ℝ) :
    leakage (n+1) a u = 2*sin a*C u n := by
  unfold leakage
  rw [Finset.sum_Ico_succ_top hn]
  have hz : (∑ j ∈ Finset.Ico 1 n, 2*sin ((((n+1:ℕ):ℝ)-j)*a)*C u j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
    rw [((quiet_iff hu).mp hq j hl hr).1,mul_zero]
  rw [hz,Nat.cast_succ,add_sub_cancel_left,one_mul,zero_add]

theorem priced (hn : 0 < n) (hu : IntegrableSpeed u) (hq : Quiet n u) (A a b : ℝ) :
    (∫ t in (0:ℝ)..turn, u t * priceAt n A a b t) =
      (sin ((n+1:ℕ)*a) + 2*b*sin (n*a) + b^2*sin ((n-1:ℕ)*a) - 2*b*cos A*sin a)
        * distance u + 2*sin a*C u n := by
  have he : (fun t => u t * priceAt n A a b t) = fun t =>
      u t*weight (n+1) a t + 2*b*(u t*weight n a t) + b^2*(u t*weight (n-1) a t)
        - 2*b*cos A*sin a*u t := by
    ext t
    unfold priceAt
    ring
  have hi (j : ℕ) := hu.mul_continuousOn (continuous_weight j a).continuousOn
  have h₀ := hi (n+1)
  have h₁ := (hi n).const_mul (2*b)
  have h₂ := (hi (n-1)).const_mul (b^2)
  have hq' : Quiet (n-1) u := fun j hj hjn => hq j hj (by omega)
  rw [he,intervalIntegral.integral_sub ((h₀.add h₁).add h₂) (hu.const_mul _),
    intervalIntegral.integral_add (h₀.add h₁) h₂, intervalIntegral.integral_add h₀ h₁]
  simp only [intervalIntegral.integral_const_mul,weighted_integral hu,leading hn hu hq,
    silent_leakage hu hq,silent_leakage hu hq']
  unfold distance
  ring

/-- Only the displacement is needed to certify the squared amplitude. -/
theorem signed_optimum (h : Gap n A a) (hu : Command (duration a) u)
    (hq : Quiet n u) (hd : distance u = turn-2*A) :
    C u n ≤ -(2*ratio n A a*sin A) := by
  let P := priceAt n A a (ratio n A a)
  have hp := priceAt_cont n A a (ratio n A a)
  have hs := sin_pos_of_pos_of_lt_pi h.bounds.1 h.bounds.2
  have ho : (∫ t in (0:ℝ)..turn, u t*P t) ≤
      ∫ t in (0:ℝ)..turn, best n A a t*P t := by
    apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hu.integrable.mul_continuousOn hp.continuousOn)
      ((fits h).integrable.mul_continuousOn hp.continuousOn)
    intro t ht
    by_cases hm : t ∈ Ioo (π-duration a/2) (π+duration a/2)
    · have he : 0 < cos a - cos t := by
        apply sub_pos.mpr
        apply (gate_open ht h.bounds.1.le h.bounds.2.le).mpr
        unfold duration turn at *
        constructor <;> linarith [hm.1,hm.2]
      rw [best,pulse_eq h.pos h.abs_lt]
      split
      · rename_i hpos
        apply mul_le_mul_of_nonneg_right (hu.bounded t ht).2
        apply nonneg_of_mul_nonneg_right _ he
        rw [sign_rule h]
        exact mul_nonneg hs.le hpos.le
      · rename_i hneg
        apply mul_le_mul_of_nonpos_right (hu.bounded t ht).1
        apply nonpos_of_mul_nonpos_right _ he
        rw [sign_rule h]
        exact mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hneg)
    rw [hu.idle t ht hm,(fits h).idle t ht hm]
  unfold P at ho
  rw [priced h.pos hu.integrable hq,priced h.pos (fits h).integrable (best_quiet h),
    best_distance h,hd,best_C h h.pos le_rfl] at ho
  simp only [↓reduceIte] at ho
  have hw := le_of_mul_le_mul_left (le_of_add_le_add_left ho) (by positivity)
  linarith

end SilentMove
