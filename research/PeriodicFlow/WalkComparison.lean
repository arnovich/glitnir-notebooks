import PeriodicFlow.FullWalk

/-! Comparison on positive time, with an integrating factor. -/
noncomputable section
namespace PeriodicFlow
open Real Set

theorem band_compare {u v : ℝ → ℝ} (rate : ℝ) (init : u 0 ≤ v 0)
    (du : ∀ t, DifferentiableAt ℝ u t) (dv : ∀ t, DifferentiableAt ℝ v t)
    (step : ∀ t : ℝ, 0 ≤ t → ∃ p q, HasDerivAt u p t ∧ HasDerivAt v q t ∧
        p + rate * u t ≤ q + rate * v t) {t : ℝ} (ht : 0 ≤ t) : u t ≤ v t := by
  let f := fun s => exp (rate*s) * (v s - u s)
  have hc : Continuous f :=
    (show Continuous (fun s => exp (rate*s)) by fun_prop).mul
      ((Differentiable.continuous dv).sub (Differentiable.continuous du))
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
    · exact Differentiable.differentiableOn
        ((show Differentiable ℝ (fun s => exp (rate*s)) by fun_prop).mul
          (Differentiable.sub dv du))
    intro s hs
    obtain ⟨p,q,hp,hq,le⟩ := step s (interior_subset hs)
    rw [show deriv f s = _ from
      (((hasDerivAt_id' s).const_mul rate).exp.mul (hq.sub hp)).deriv]
    rw [Pi.sub_apply]
    nlinarith only [mul_le_mul_of_nonneg_left le (exp_pos (rate*s)).le]
  have z : 0 ≤ f 0 := mul_nonneg (exp_pos _).le (sub_nonneg.mpr init)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (z.trans (hm (mem_Ici.mpr le_rfl) ht ht)) (exp_pos _))

theorem walk_diff (a : ℝ) (n : ℕ) (k : ℤ) : Differentiable ℝ (walk a n k) := by
  cases n with
  | zero =>
    rw [show walk a 0 k = fun t => if k = 0 then 1/a^2 * exp (-t) else 0 by
      funext t; rw [walk]]
    split <;> fun_prop
  | succ n => exact fun t => (walk_deriv a n k t).differentiableAt

theorem walk_nonneg {a t : ℝ} (ha : 0 ≤ a) (n : ℕ) (k : ℤ) (ht : 0 ≤ t) :
    0 ≤ walk a n k t := by
  induction n generalizing k t with
  | zero => rw [walk]; split <;> positivity
  | succ n ih =>
    refine band_compare (u := fun _ => 0) (v := walk a (n+1) k) (bandRate k)
      (by simp [walk_initial]) (differentiable_const _) (walk_diff _ _ _) ?_ ht
    intro s hs
    refine ⟨_,_,hasDerivAt_const _ _,walk_deriv a n k s,?_⟩
    have h : 0 ≤ walkStep a (walk a n) k s :=
      mul_nonneg (by positivity) (add_nonneg (ih (k+1) hs) (ih (k-1) hs))
    linarith

def pulse (b L : ℝ) (n : ℕ) (t : ℝ) := b * exp (-L*t) * (1-exp (-t))^n

theorem pulse_deriv (b L : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (pulse b L (n+1))
      (((n:ℝ)+1) * pulse b L n t * exp (-t) - L * pulse b L (n+1) t) t := by
  have x := (((hasDerivAt_id' t).const_mul (-L)).exp).const_mul b
  have y := ((hasDerivAt_id' t).neg.exp.const_sub 1).pow (n+1)
  unfold pulse
  convert x.mul y using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply,Pi.neg_apply,pow_succ]
  ring

theorem pulse_nonneg {b : ℝ} (hb : 0 ≤ b) (L : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ pulse b L n t := by
  have : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  unfold pulse
  positivity

end PeriodicFlow
