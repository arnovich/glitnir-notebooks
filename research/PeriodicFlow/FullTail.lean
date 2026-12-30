import PeriodicFlow.FullRadius

/-! Splitting a uniform tail guarantee into separate loss and cost caps. -/
noncomputable section
namespace PeriodicFlow
open Real Set Filter Topology

theorem residual_tail {D C : ℝ → ℝ} {u x y : ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hD : MonotoneOn D (Ici 0)) (hC : MonotoneOn C (Ici 0))
    (cap : ∃ B, ∀ t, 0 ≤ t → C t ≤ B)
    (tail : ∀ t, u ≤ t → (x + (D t - D u)) * exp (C t - C u) ≤ y) :
    ∃ c d : ℝ, (∀ t, u ≤ t → C t - C u ≤ c) ∧ (∀ t, u ≤ t → D t - D u ≤ d) ∧
      (x+d) * exp c ≤ y := by
  let S := (fun t => C t - C u) '' Ici u
  let c := sSup S
  obtain ⟨B,hB⟩ := cap
  have bdd : BddAbove S := by
    refine ⟨B - C u,?_⟩
    rintro _ ⟨t,mt,rfl⟩
    exact by dsimp only; linarith only [hB t (hu.trans mt)]
  have ne : S.Nonempty := ⟨_,u,mem_Ici.mpr le_rfl,rfl⟩
  have hy : x ≤ y := by simpa using tail u le_rfl
  refine ⟨c,y / exp c - x,fun t ht => le_csSup bdd ⟨t,ht,rfl⟩,?_,?_⟩
  · intro s hs
    rw [le_sub_iff_add_le,add_comm]
    have hn := add_nonneg hx (sub_nonneg.mpr (hD hu (hu.trans hs) hs))
    rcases hn.eq_or_lt with hz | hp
    · rw [← hz]
      exact div_nonneg (hx.trans hy) (exp_pos _).le
    have py : 0 < y := (mul_pos hp (exp_pos _)).trans_le (tail s hs)
    rw [le_div_iff₀ (exp_pos _),mul_comm,← le_div_iff₀ hp,← le_log_iff_exp_le (div_pos py hp)]
    apply csSup_le ne
    rintro _ ⟨t,ht,rfl⟩
    have hu' : u ≤ max s t := hs.trans (le_max_left _ _)
    have hd := hD (hu.trans hs) (hu.trans hu') (le_max_left s t)
    have hc := hC (hu.trans ht) (hu.trans hu') (le_max_right s t)
    rw [le_log_iff_exp_le (div_pos py hp),le_div_iff₀ hp,mul_comm]
    exact (mul_le_mul (by linarith : x + (D s - D u) ≤ x + (D (max s t) - D u))
      (exp_le_exp.mpr (by linarith : C t - C u ≤ C (max s t) - C u)) (exp_pos _).le
      (by linarith)).trans (tail _ hu')
  rw [add_sub_cancel,div_mul_cancel₀ _ (exp_pos _).ne']

theorem full_cost_mono (a : ℝ) (n : ℕ) : MonotoneOn (fullCost a n) (Ici 0) :=
  primitive_mono (((full_mass_cont a n).pow 2).div_const 2) (fun _ => by positivity)

theorem full_loss_mono (a : ℝ) (n : ℕ) : MonotoneOn (fullLoss a n) (Ici 0) :=
  primitive_mono (full_defect_cont a n) (fun _ => by unfold fullDefect; positivity)

/-- Even unlimited order and arbitrary subdivisions cannot beat this initial
error threshold under this scalar update on this family. -/
theorem full_radius_ceiling {a x : ℝ} {n : ℕ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (pass : FullAt a x n) : x ≤ exp (-(a^2)/4) := by
  have le : ∀ᶠ t : ℝ in atTop, x ≤ exp (-((1-exp (-t))*a^2/4)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have h := ResidualCuts.prefix pass (full_loss_mono a n) (full_cost_mono a n)
      le_rfl hx le_rfl (show 0 ≤ t/2 by positivity)
    rw [sub_self,add_zero] at h
    have b := full_cost_low ha n (show (0:ℝ) ≤ t/2 by positivity)
    rw [mul_zero,exp_zero,show -2*(t/2) = -t by ring] at b
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr b) hx).trans h.le
  have lim := (Real.continuous_exp.tendsto _).comp
    (((tendsto_exp_neg_atTop_nhds_zero.const_sub 1).mul_const (a^2)).div_const 4).neg
  simpa only [sub_zero,one_mul,neg_div] using (ge_of_tendsto lim le : x ≤ _)

end PeriodicFlow
