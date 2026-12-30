import PeriodicFlow.ConfinedWalk

/-! On every fixed time interval the shear residual has the factorial
lower bound with any base below one. The constant may depend on the
chosen base and time horizon, but not on the amplitude or order. -/
noncomputable section
namespace PeriodicFlow
open Real

variable {L : ℕ} {σ a t T : ℝ}

private theorem confined_band (hσ : 0 < σ) (hlt : σ < 1)
    (wide : σ*((L:ℝ)+1) ≤ L) (ha : 0 < a) (n : ℕ) (ht : 0 ≤ t) :
    ∃ k ∈ bandKeys n, pulse (σ^n * fullAmp a n) (1+(L:ℝ)^2) n t ≤
      ((bandKeys L).card:ℝ) * walk a n k t := by
  obtain ⟨k,_,best⟩ := Finset.exists_max_image (bandKeys L)
    (fun j => walk a n j t) ⟨0,confined_center L⟩
  have high : confinedSum L a n t ≤ ∑ _j ∈ bandKeys L, ((L:ℝ)+1) * walk a n k t := by
    refine Finset.sum_le_sum fun j hj => ?_
    have le : confinedTent L j ≤ (L:ℝ)+1 := sub_le_self _ (abs_nonneg _)
    exact mul_le_mul le (best j hj) (walk_nonneg ha.le n j ht) (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul] at high
  have low := (confined_weighted hσ hlt wide ha n ht).trans high
  have le : pulse (σ^n * fullAmp a n) (1+(L:ℝ)^2) n t ≤
      ((bandKeys L).card:ℝ) * walk a n k t := by
    apply (mul_le_mul_iff_right₀ (show 0 < (L:ℝ)+1 by positivity)).mp
    unfold pulse at low ⊢
    linarith only [low]
  by_cases hk : k ∈ bandKeys n
  · exact ⟨k,hk,le⟩
  rw [bandKeys,Finset.mem_Icc] at hk
  rw [walk_support a n k (by rw [lt_abs]; omega),mul_zero] at le
  exact ⟨0,confined_center n,le.trans (mul_nonneg (by positivity) (walk_nonneg ha.le n 0 ht))⟩

theorem confined_walk (hσ : 0 < σ) (hlt : σ < 1) (T : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a : ℝ}, 0 < a → ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ T →
      ∃ k ∈ bandKeys n,
        c * exp (-t) * (1/a^2) * ((σ*a*(1-exp (-t)))^n / (n.factorial:ℝ)) ≤
          walk a n k t := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1 / (1-σ))
  have wide : σ * ((L:ℝ)+1) ≤ L := by
    rw [div_lt_iff₀ (by linarith only [hlt])] at hL
    linarith only [hL,hlt]
  have hc : 0 < ((bandKeys L).card:ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0,confined_center L⟩)
  refine ⟨exp (-(L:ℝ)^2*T) / (bandKeys L).card,by positivity,?_⟩
  intro a ha n t ht htT
  obtain ⟨k,hk,low⟩ := confined_band hσ hlt wide ha n ht
  refine ⟨k,hk,?_⟩
  apply (mul_le_mul_iff_right₀ hc).mp
  refine le_trans ?_ low
  have q : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have heat : exp (-(L:ℝ)^2*T) * exp (-t) ≤ exp (-(1+(L:ℝ)^2)*t) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left htT (sq_nonneg (L:ℝ))]
  calc
    _ = exp (-(L:ℝ)^2*T) * exp (-t) *
        (σ^n * fullAmp a n * (1-exp (-t))^n) := by
      unfold fullAmp
      rw [mul_pow,mul_pow]
      field_simp
    _ ≤ _ := by
      unfold pulse
      have := amp_nn ha.le n
      exact (mul_le_mul_of_nonneg_right heat (by positivity)).trans_eq (by ring)

theorem confined_residual (hσ : 0 < σ) (hlt : σ < 1) (T : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a : ℝ}, 0 < a → ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t ≤ T →
      ∃ k ∈ Finset.Icc (-(n:ℤ)-1) ((n:ℤ)+1),
        c * exp (-2*t) * (1/a) * ((σ*a*(1-exp (-t)))^n / (n.factorial:ℝ)) ≤
          |lastAction a n k t| := by
  obtain ⟨c,hc,walk_low⟩ := confined_walk hσ hlt T
  refine ⟨c/2,by positivity,?_⟩
  intro a ha n t ht htT
  obtain ⟨k,hk,lo⟩ := walk_low ha n ht htT
  refine ⟨k+1,?_,?_⟩
  · rw [bandKeys,Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    omega
  rw [last_abs ha.le n (k+1) ht, walkStep,add_sub_cancel_right]
  have extra := lo.trans (le_add_of_nonneg_left (walk_nonneg ha.le n (k+1+1) ht))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left extra (show 0 ≤ a/2 * exp (-t) by positivity))
  rw [show -2*t = -t + -t by ring,exp_add]
  exact le_of_eq (by field_simp)

end PeriodicFlow
