import PeriodicFlow.ConfinedTent

/-! The damping of any path in a fixed band is bounded by the largest
heat rate in that band. This cost is independent of the order. -/
noncomputable section
namespace PeriodicFlow
open Real

variable {L : ℕ} {σ a t : ℝ}

private def confinedRate (L : ℕ) (a : ℝ) (n : ℕ) (s : ℝ) :=
  ∑ k ∈ bandKeys L, confinedTent L k *
    (walkStep a (walk a n) k s - bandRate k * walk a (n+1) k s)

private theorem confined_deriv (L : ℕ) (a : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (confinedSum L a (n+1)) (confinedRate L a n s) s := by
  unfold confinedSum confinedRate
  apply HasDerivAt.fun_sum
  intro k _
  exact (walk_deriv a n k s).const_mul _

private theorem confined_loss (L : ℕ) (ha : 0 ≤ a) (n : ℕ) (ht : 0 ≤ t) :
    (∑ k ∈ bandKeys L, confinedTent L k * walkStep a (walk a n) k t) ≤
      confinedRate L a n t + (1+(L:ℝ)^2) * confinedSum L a (n+1) t := by
  rw [confinedRate,confinedSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hi := pow_le_pow_left₀ (abs_nonneg _) (confined_abs hk) 2
  rw [sq_abs] at hi
  unfold bandRate
  have weight := mul_nonneg (confined_pos hk).le (walk_nonneg ha (n+1) k ht)
  linarith only [mul_le_mul_of_nonneg_right hi weight]

private def confinedAmp (L : ℕ) (σ a : ℝ) (n : ℕ) :=
  σ^n * ((L:ℝ)+1) * fullAmp a n

theorem confined_weighted (hσ : 0 < σ) (hlt : σ < 1)
    (wide : σ*((L:ℝ)+1) ≤ L) (ha : 0 < a) (n : ℕ) (ht : 0 ≤ t) :
    pulse (σ^n * ((L:ℝ)+1) * fullAmp a n) (1+(L:ℝ)^2) n t ≤ confinedSum L a n t := by
  change pulse (confinedAmp L σ a n) _ _ _ ≤ _
  induction n generalizing t with
  | zero =>
    rw [confinedSum,Finset.sum_eq_single_of_mem 0 (confined_center L)]
    · simp [pulse,walk,confinedAmp,confinedTent,fullAmp]
      have low := exp_le_exp.mpr (show -(1+(L:ℝ)^2)*t ≤ -t by
        linarith only [mul_nonneg (sq_nonneg (L:ℝ)) ht])
      rw [← mul_assoc,← neg_add_rev]
      exact mul_le_mul_of_nonneg_left low (by positivity)
    intro k _ hk
    simp [walk,hk]
  | succ n ih =>
    let D := 1+(L:ℝ)^2
    refine band_compare (u := pulse (confinedAmp L σ a (n+1)) D (n+1))
      (v := confinedSum L a (n+1)) D (by simp [pulse,confinedSum,walk_initial])
      (fun s => (pulse_deriv _ _ _ _).differentiableAt)
      (fun s => (confined_deriv _ _ _ _).differentiableAt) ?_ ht
    intro s hs
    refine ⟨_,_,pulse_deriv _ _ _ s,confined_deriv _ _ _ s,?_⟩
    rw [sub_add_cancel]
    have eq : ((n:ℝ)+1)*pulse (confinedAmp L σ a (n+1)) D n s * exp (-s) =
        a*σ*exp (-s)*pulse (confinedAmp L σ a n) D n s := by
      unfold pulse confinedAmp
      rw [pow_succ σ]
      have step := congrArg (fun x => σ^n * σ * ((L:ℝ)+1) * x * exp (-D*s) *
        (1-exp (-s))^n * exp (-s)) (amp_succ a n)
      linarith only [step]
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (ih hs) (by positivity)).trans
      ((confined_step ha.le n hs wide hlt).trans (confined_loss L ha.le n hs))

end PeriodicFlow
