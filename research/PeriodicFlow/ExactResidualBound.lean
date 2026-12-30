import PeriodicFlow.ConfinedLower
import PeriodicFlow.VerticalNorm

/-! Exact third Sobolev norm of the shear residual with both conjugate
waves included. The time change removes the two common damping factors. -/
noncomputable section
namespace PeriodicFlow
open Real Set

def exactResidual (a : ℝ) (n : ℕ) (t : ℝ) :=
  √(4*π^3) * √(∑ k ∈ bandKeys (n+1), bandRate k ^ 3 * (lastAction a n k t)^2)

def exactE (a : ℝ) (n : ℕ) (q : ℝ) :=
  exactResidual a n (-log (1-q)) / (1-q)^2

theorem exactResidual_cont (a : ℝ) (n : ℕ) : Continuous (exactResidual a n) := by
  apply Continuous.const_mul
  apply Continuous.sqrt
  refine continuous_finsetSum _ fun i _ => ?_
  have h₁ := walk_cont a n (i+1)
  have h₂ := walk_cont a n (i-1)
  unfold lastAction shearAction signedTerm
  fun_prop

theorem exactE_cont (a : ℝ) (n : ℕ) : ContinuousOn (exactE a n) (Ico 0 1) := by
  have pos : ∀ q ∈ Ico (0:ℝ) 1, 1-q ≠ 0 := fun _ hq => (sub_pos.mpr hq.2).ne'
  apply ContinuousOn.div _ _ (fun q hq => pow_ne_zero 2 (pos q hq))
  · exact (exactResidual_cont a n).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).log pos).neg
  exact (continuousOn_const.sub continuousOn_id).pow 2

theorem exactE_nonneg (a : ℝ) (n : ℕ) (q : ℝ) : 0 ≤ exactE a n q := by
  unfold exactE exactResidual
  positivity

theorem exactResidual_lower (a : ℝ) (n : ℕ) (t : ℝ) (k : ℤ)
    (hk : k ∈ Finset.Icc (-(n:ℤ)-1) ((n:ℤ)+1)) :
    |lastAction a n k t| ≤ exactResidual a n t := by
  have mem : k ∈ bandKeys (n+1) := by
    rw [bandKeys,Finset.mem_Icc]
    rw [Finset.mem_Icc] at hk
    omega
  have rate : 1 ≤ bandRate k := le_add_of_nonneg_right (sq_nonneg _)
  have vol : 1 ≤ √(4*π^3) := by
    apply one_le_sqrt.mpr
    linarith only [one_le_pow₀ (show 1 ≤ π by linarith [Real.pi_gt_three]) (n := 3)]
  unfold exactResidual
  refine le_trans ?_ (le_mul_of_one_le_left (sqrt_nonneg _) vol)
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ rate)).trans
    (Finset.single_le_sum (f := fun j => bandRate j ^ 3 * (lastAction a n j t)^2)
      (fun j _ => by unfold bandRate; positivity) mem)

private theorem exact_mode_bound {a q : ℝ} (ha : 0 < a) (n : ℕ) (hq : q ∈ Ico (0:ℝ) 1)
    (k : ℤ) :
    |lastAction a n k (-log (1-q))| ≤ (1-q)^2 / a * ((a*q)^n / (n.factorial:ℝ)) := by
  have pos := sub_pos.mpr hq.2
  have ht := neg_nonneg.mpr (log_nonpos pos.le (sub_le_self 1 hq.1))
  rw [last_abs ha.le n k ht,walkStep]
  refine (mul_le_mul_of_nonneg_left (add_le_add (walk_upper ha.le n (k+1) ht)
    (walk_upper ha.le n (k-1) ht)) (by positivity : 0 ≤ a/2 * exp (- -log (1-q)))).trans_eq ?_
  unfold pulse fullAmp
  rw [neg_neg,neg_one_mul,neg_neg,exp_log pos,sub_sub_cancel,mul_pow]
  field_simp
  ring

private theorem exact_norm_bound {n : ℕ} {R : ℝ} {f : ℤ → ℝ}
    (hR : 0 ≤ R) (hf : ∀ k, |f k| ≤ R) :
    √(∑ k ∈ bandKeys (n+1), bandRate k ^ 3 * (f k)^2) ≤ ((n:ℝ)+2)^4 * R := by
  let B := (n:ℝ)+2
  have bp : 0 ≤ B := by unfold B; positivity
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h (k : ℤ) (hk : k ∈ bandKeys (n+1)) :
      bandRate k ^ 3 * (f k)^2 ≤ (B^2)^3 * R^2 := by
    have rb : bandRate k ≤ B^2 := by
      refine (vertical_rate_bound hk).trans ?_
      unfold B
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    have fb := pow_le_pow_left₀ (abs_nonneg _) (hf k) 2
    rw [sq_abs] at fb
    exact mul_le_mul (pow_le_pow_left₀ (by unfold bandRate; positivity) rb 3) fb
      (sq_nonneg _) (by positivity)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,bandKeys_card]
  have count : ((2*(n+1)+1:ℕ):ℝ) ≤ B^2 := by
    unfold B
    push_cast
    linarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ (B^2)^3 * R^2)).trans_eq ?_
  change _ = (B^4*R)^2
  ring

theorem exactE_pointwise {a q : ℝ} (ha : 0 < a) (n : ℕ) (hq : q ∈ Ico (0:ℝ) 1) :
    |exactE a n q| ≤ √(4*π^3) * ((n:ℝ)+2)^4 / a * ((a*q)^n / (n.factorial:ℝ)) := by
  have pos := sub_pos.mpr hq.2
  have q₀ := hq.1
  rw [abs_of_nonneg (exactE_nonneg _ _ _),exactE,exactResidual,div_le_iff₀ (by positivity)]
  have norm := exact_norm_bound (n := n) (f := fun k => lastAction a n k (-log (1-q)))
    (by positivity) (exact_mode_bound ha n hq)
  refine (mul_le_mul_of_nonneg_left norm (sqrt_nonneg _)).trans_eq ?_
  ring

end PeriodicFlow
