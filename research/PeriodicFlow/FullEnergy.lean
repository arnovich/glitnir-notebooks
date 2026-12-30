import PeriodicFlow.FullWalk

/-! Integrated energy of a finite transported scalar. Cancellation in the
signed sum keeps the transport term out of the cost bound. -/
noncomputable section
namespace PeriodicFlow
open Real MeasureTheory Set

def bandKeys (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)

theorem bandKeys_card (n : ℕ) : (bandKeys n).card = 2*n+1 := by
  rw [bandKeys,Int.card_Icc]
  omega

def shearEnergy (a : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ bandKeys n, (shearSum a n k t)^2

theorem shear_sum_off_band (a : ℝ) (n : ℕ) (k : ℤ) (hk : k ∉ bandKeys n) (t : ℝ) :
    shearSum a n k t = 0 := by
  unfold shearSum
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [bandKeys, Finset.mem_Icc] at hk
  rw [signedTerm, walk_support a j k (by rw [lt_abs]; omega), mul_zero]

/-- Every nonzero forward exchange corresponds to a backward exchange on
the same edge. Endpoint terms vanish by support of the partial sum. -/
theorem shear_skew (a : ℝ) (n : ℕ) (t : ℝ) :
    (∑ k ∈ bandKeys n, 2 * shearSum a n k t * shearAction a (shearSum a n) k t) = 0 := by
  let f (k : ℤ) := shearSum a n k t
  have inside (k : ℤ) (h : f k ≠ 0) : k ∈ bandKeys n := by
    by_contra hk
    exact h (shear_sum_off_band a n k hk t)
  have terms : ∑ k ∈ bandKeys n, f k * f (k+1) =
      ∑ k ∈ bandKeys n, f k * f (k-1) := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => k+1) ?_ ?_ ?_ ?_
    · intro k _ h
      exact inside _ (right_ne_zero_of_mul h)
    · intro i _ _ j _ _ he
      exact add_right_cancel he
    · intro j _ hj
      refine ⟨j-1, inside _ (right_ne_zero_of_mul hj), ?_, sub_add_cancel _ _⟩
      rw [sub_add_cancel,mul_comm]
      exact hj
    intro k _ _
    rw [add_sub_cancel_right,mul_comm]
  calc
    _ = a * exp (-t) * ∑ k ∈ bandKeys n, (f k * f (k+1) - f k * f (k-1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold f shearAction
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib,terms,sub_self,mul_zero]

def shearEnergyRate (a : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ bandKeys n, 2 * shearSum a n k t *
    (shearAction a (shearSum a n) k t - lastAction a n k t - bandRate k * shearSum a n k t)

theorem shear_energy_deriv (a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (shearEnergy a n) (shearEnergyRate a n t) t := by
  unfold shearEnergy shearEnergyRate
  apply HasDerivAt.fun_sum
  intro k _
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using (shear_sum_deriv a n k t).fun_pow 2

theorem shear_energy_initial (a : ℝ) (n : ℕ) :
    shearEnergy a n 0 = (1/a^2)^2 := by
  have h : (0:ℤ) ∈ bandKeys n := by rw [bandKeys,Finset.mem_Icc]; omega
  rw [shearEnergy,Finset.sum_eq_single_of_mem 0 h]
  · simp [shear_sum_initial]
  intro k _ hk
  simp [shear_sum_initial,hk]

theorem shear_energy_rate {a R t : ℝ} {n : ℕ} (ht : 0 ≤ t)
    (hr : ∀ k : ℤ, |lastAction a n k t| ≤ R * exp (-t)) :
    shearEnergyRate a n t + shearEnergy a n t ≤ (2*(n:ℝ)+1)*R^2 * exp (-t) := by
  have h (k : ℤ) : (lastAction a n k t)^2 ≤ R^2 * exp (-t) := by
    have d := pow_le_pow_left₀ (abs_nonneg _) (hr k) 2
    rw [sq_abs,mul_pow] at d
    exact d.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr ht)) (by decide)) (sq_nonneg _))
  have rhs : (2*(n:ℝ)+1)*R^2 * exp (-t) =
      ∑ k ∈ bandKeys n,
        (2*shearSum a n k t*shearAction a (shearSum a n) k t + R^2 * exp (-t)) := by
    rw [Finset.sum_add_distrib,shear_skew,zero_add,Finset.sum_const,nsmul_eq_mul,bandKeys_card]
    push_cast
    ring
  rw [rhs,shearEnergyRate,shearEnergy,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold bandRate
  linarith only [h k, sq_nonneg (shearSum a n k t + lastAction a n k t),
    sq_nonneg ((k:ℝ)*shearSum a n k t)]

theorem shear_energy_bound {a R T : ℝ} {n : ℕ} (ht : 0 ≤ T)
    (hr : ∀ t : ℝ, 0 ≤ t → ∀ k : ℤ, |lastAction a n k t| ≤ R * exp (-t)) :
    (∫ t in (0:ℝ)..T, shearEnergy a n t) ≤ (1/a^2)^2 + (2*(n:ℝ)+1)*R^2 := by
  let C := (2*(n:ℝ)+1)*R^2
  let F (t : ℝ) := shearEnergy a n t + (∫ s in (0:ℝ)..t, shearEnergy a n s) + C * exp (-t)
  let d (t : ℝ) := shearEnergyRate a n t + shearEnergy a n t - C * exp (-t)
  have cont : Continuous (shearEnergy a n) :=
    continuous_iff_continuousAt.mpr fun t => (shear_energy_deriv a n t).continuousAt
  have deriv (t : ℝ) : HasDerivAt F (d t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 t)
      cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
    have he := ((hasDerivAt_id' t).neg.exp).const_mul C
    simpa [F,d,sub_eq_add_neg] using ((shear_energy_deriv a n t).fun_add hi).fun_add he
  have dec : AntitoneOn F (Ici 0) := by
    have cf : Continuous F :=
      continuous_iff_continuousAt.mpr fun t => (deriv t).continuousAt
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) cf.continuousOn
      (fun t _ => (deriv t).hasDerivWithinAt) ?_
    intro t h
    have p : 0 ≤ t := interior_subset h
    exact sub_nonpos.mpr (shear_energy_rate p (hr t p))
  have step := dec (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [F,neg_zero,exp_zero,mul_one,intervalIntegral.integral_same,add_zero,
    shear_energy_initial] at step
  have nonneg : 0 ≤ shearEnergy a n T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have rem : 0 ≤ C * exp (-T) := by unfold C; positivity
  exact le_trans (le_trans (le_add_of_nonneg_left nonneg) (le_add_of_nonneg_right rem)) step

end PeriodicFlow
