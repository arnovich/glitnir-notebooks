import PeriodicFlow.FullLower

/-! No partition can evade the cost paid after a fixed early loss. -/
noncomputable section
namespace PeriodicFlow
open Real MeasureTheory Set Filter Topology

theorem primitive_mono {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) :
    MonotoneOn (fun t => ∫ s in (0:ℝ)..t, f s) (Ici 0) := by
  intro u _ v _ h
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u v)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun t _ => hn t)

theorem full_prefix {a : ℝ} {n : ℕ} (p : FullPass a n) {s T : ℝ}
    (hs : 0 ≤ s) (hT : s ≤ T) :
    fullLoss a n s * exp (fullCost a n T - fullCost a n s) < 1 := by
  have hd : MonotoneOn (fullLoss a n) (Ici 0) :=
    primitive_mono (full_defect_cont a n) (fun _ => by unfold fullDefect; positivity)
  have hc : MonotoneOn (fullCost a n) (Ici 0) :=
    primitive_mono (((full_mass_cont a n).pow 2).div_const 2) (fun _ => by positivity)
  simpa only [show fullLoss a n 0 = 0 by simp [fullLoss],sub_zero,zero_add] using
    ResidualCuts.prefix p hd hc le_rfl le_rfl hs hT

theorem full_cost_low {a u v : ℝ} (ha : 0 ≤ a) (n : ℕ) (huv : u ≤ v) :
    (exp (-2*u)-exp (-2*v))*a^2/4 ≤ fullCost a n v - fullCost a n u := by
  have h : Continuous (fun t => (fullMass a n t)^2/2) := ((full_mass_cont a n).pow 2).div_const 2
  unfold fullCost
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 u) (h.intervalIntegrable u v), add_sub_cancel_left]
  have hi : Continuous (fun t : ℝ => (a * exp (-t))^2/2) := by fun_prop
  have eq : (∫ t in u..v, (a * exp (-t))^2/2) =
      (-a^2/4 * exp (-2*v)) - (-a^2/4 * exp (-2*u)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -a^2/4 * exp (-2*t)) (fun t _ => ?_) (hi.intervalIntegrable _ _)
    convert (((hasDerivAt_id' t).const_mul (-2:ℝ)).exp.const_mul (-a^2/4)) using 1
    rw [show -2*t = -t + -t by ring,exp_add]
    ring
  refine le_trans (le_of_eq ((show (exp (-2*u)-exp (-2*v))*a^2/4 =
      (-a^2/4 * exp (-2*v)) - (-a^2/4 * exp (-2*u)) by ring).trans eq.symm)) ?_
  refine intervalIntegral.integral_mono_on huv (hi.intervalIntegrable _ _)
    (h.intervalIntegrable _ _) fun t _ => ?_
  have h₀ : a * exp (-t) ≤ fullMass a n t :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ _) (by norm_num)

theorem full_window {d : ℝ} (hd : d < 1) :
    ∃ s T : ℝ, 0 < s ∧ 2*s ≤ T ∧ d ≤ exp (-2*(2*s)) - exp (-2*T) := by
  obtain ⟨e,he,he'⟩ := exists_between (max_lt hd zero_lt_one)
  have he0 := (le_max_right d (0:ℝ)).trans_lt he
  have he1 := (le_max_left d (0:ℝ)).trans_lt he
  let s := -log e / 4
  have hs : 0 < s := div_pos (neg_pos.mpr (log_neg he0 he')) (by norm_num)
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (4*s)).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (sub_pos.mpr he1)))).exists
  refine ⟨s,t/2,hs,by linarith,?_⟩
  rw [show -2*(2*s) = log e by unfold s; ring,exp_log he0,show -2*(t/2) = -t by ring]
  linarith

theorem full_reject (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ c * fullScale a → ¬ FullPass a n := by
  obtain ⟨d,hcd,hd⟩ := exists_between hc'
  obtain ⟨s,T,hs,ht,window⟩ := full_window hd
  filter_upwards [full_amp_low c d _ hc hcd hd (short_pos hs), eventually_ge_atTop 0,
    eventually_ge_atTop (shortBase s / (s/4 * exp (-6*s)))] with a low ha large
  intro n hn pass
  have loss := full_loss_low ha hs n ((div_le_iff₀ (by positivity)).mp large)
  have cost := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right window (sq_nonneg a))
    (by norm_num : (0:ℝ) ≤ 4)).trans (full_cost_low ha n ht)
  have nn := mul_nonneg (amp_nn ha n) (pow_nonneg (short_pos hs).le (n+1))
  exact (full_prefix pass (by positivity) ht).not_ge ((low n hn).trans
    (mul_le_mul loss (exp_le_exp.mpr cost) (exp_pos _).le (nn.trans loss)))

end PeriodicFlow
