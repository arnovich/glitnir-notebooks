import PeriodicFlow.OrderSeries
import PeriodicFlow.OrderSchedule

/-! Every admissible schedule yields regularity at any finite order. -/
namespace PeriodicFlow

theorem order_estimates (a b : ℝ) (r : ℕ) :
    ∃ (S : Finset RefGrid) (z g : ℝ → Spectrum), FiniteTrial S z g ∧
      z 0 = axisWave 0 1 1 a + axisWave 1 2 1 b ∧
      (∀ t : ℝ, 0 ≤ t → mass (velocity frequency (z t)) ≤
        (|a|+|b|+orderSize a b r*(1-Real.exp (-t)))*Real.exp (-t)) ∧
      (∀ t : ℝ, 0 ≤ t → mass (residualDefect (z t) (g t)) ≤
        |a| * orderAmp a b r * Real.exp (-t)^2*(1-Real.exp (-t))^r) := by
  obtain ⟨S,w,g,h⟩ := order_state a b r
  have full := order_trial_path h.trial a
  refine ⟨_,_,_,full,by simp [orderPath, h.init],?_,?_⟩
  · intro t ht
    refine (order_vel_bound (axis_trial 0 1 a) h.trial t).trans ?_
    rw [order_vel_scale, unit_velocity, mass_scale _ (Real.exp_pos _).le]
    exact (add_le_add (mul_le_mul_of_nonneg_left (axis_size 0 1 1 a) (Real.exp_pos _).le)
      (h.size t ht)).trans_eq (by ring)
  intro t ht
  have off := full.defect_zero t
  have fin : Summable fun k => ‖orderDefect a w g t k‖ :=
    summable_of_ne_finset_zero (s := sumSupport ({axisKey 0 1, axisKey 0 (-1)} ∪ S))
      (fun k hk => by rw [orderDefect, off k hk, norm_zero])
  refine le_trans ?_ (h.defect t ht)
  refine fin.tsum_le_tsum ?_ (velocity_series off)
  intro k
  change ‖orderDefect a w g t k‖ ≤ ‖frequency k • orderDefect a w g t k‖
  by_cases zero : orderDefect a w g t k = 0
  · simp [zero]
  have hk : k ≠ 0 := by
    rintro rfl
    simpa using (h.shape t 0 zero).1
  rw [norm_smul, Real.norm_of_nonneg (frequency_nonneg _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (lattice_gap k hk)

theorem order_root {a b x : ℝ} {r : ℕ}
    (sched : Schedule (|a|+|b|) (orderSize a b r) (|a| * orderAmp a b r) r 0 x) :
    RegularBall (axisWave 0 1 1 a + axisWave 1 2 1 b) x := by
  obtain ⟨_,_,_,trial,init,size,loss⟩ := order_estimates a b r
  rw [← init]
  exact chain_root trial (sched.chain trial (by positivity) (order_size_pos ..)
    (mul_nonneg (abs_nonneg _) (order_amp_pos ..)) size loss)

end PeriodicFlow
