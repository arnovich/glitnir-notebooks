import PeriodicFlow.OrderObstruction

/-! Any finite sequence of certified decay levels produces a trial chain.
Coincident levels can be skipped. At decay zero, a uniform tail bound
closes the chain instead of invoking a time corresponding to zero. -/
namespace PeriodicFlow
open Filter

variable {m u A x z : ℝ} {r : ℕ}

private theorem radius_cap (cuts : LadderCuts m u A r z x) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (cap : z ≤ 1) : x < 1 := by
  have bound := ladder_at_level hA cuts hx hz le_rfl
  rw [sub_self,mul_zero,add_zero] at bound
  have fee := ladder_cost_mono m u ⟨le_rfl,zero_le_one⟩ ⟨hz,cap⟩ hz
  have nonneg : 0 ≤ orderCost m u z := by simpa [orderCost] using fee
  exact lt_of_le_of_lt (le_mul_of_one_le_right hx (Real.one_le_exp_iff.mpr nonneg)) bound

private theorem to_chain {S : Finset RefGrid} {p g : ℝ → Spectrum}
    (trial : FiniteTrial S p g) (hm : 0 ≤ m) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (size : ∀ t : ℝ, 0 ≤ t → mass (velocity frequency (p t)) ≤
      (m+u*(1-Real.exp (-t))) * Real.exp (-t))
    (defect : ∀ t : ℝ, 0 ≤ t → mass (residualDefect (p t) (g t)) ≤
      A * Real.exp (-t)^2 * (1-Real.exp (-t))^r)
    (cuts : LadderCuts m u A r z x) :
    ∀ a v : ℝ, 0 ≤ a → Real.exp (-a) = z → 0 ≤ v → v ≤ x → TrialChain S p g a v := by
  induction cuts with
  | endpt _ =>
    intro a v _ eq
    exact False.elim ((Real.exp_pos (-a)).ne' eq)
  | @step z t x y top bot rest left cap right pos cut next ih =>
    intro a v ha eq hv vx
    have le := right.trans (cut.trans left)
    have fee := ladder_cost_mono m u ⟨pos,le.trans cap⟩ ⟨pos.trans le,cap⟩ le
    have loss := ladder_loss_mono r ⟨sub_nonneg.mpr cap,sub_le_self _ (pos.trans le)⟩
      ⟨sub_nonneg.mpr (le.trans cap),sub_le_self _ pos⟩ (sub_le_sub_left le _)
    have hD := mul_nonneg hA (sub_nonneg.mpr loss)
    have raised := le_trans (le_mul_of_one_le_right (add_nonneg (hv.trans vx) hD)
      (Real.one_le_exp_iff.mpr (sub_nonneg.mpr fee))) next
    have vy := vx.trans ((le_add_of_nonneg_right hD).trans raised)
    have hy := hv.trans vy
    have advance := (mul_le_mul_of_nonneg_right (add_le_add_left vx _)
      (Real.exp_pos _).le).trans next
    have small := radius_cap rest hA hy (pos.trans right) (cut.trans (left.trans cap))
    have upper := eq.le.trans left
    rcases (pos.trans right).eq_or_lt with zero | ht
    · have hbot : bot = 0 := le_antisymm (right.trans zero.ge) pos
      subst bot
      exact .last
        (fun s hs => order_cost_budget trial hm hu size ha hs upper cap le_rfl (Real.exp_pos _).le)
        (fun s hs => order_loss_budget trial hA defect ha hs upper cap le_rfl (Real.exp_pos _).le)
        (advance.trans_lt small)
    rcases cut.eq_or_lt with same | below
    · exact ih a v ha (eq.trans same.symm) hv vy
    let b := -Real.log t
    have decay : Real.exp (-b) = t := by simp [b,Real.exp_log ht]
    have hab : a < b := by
      have drop : Real.exp (-b) < Real.exp (-a) := by rwa [decay,eq]
      exact neg_lt_neg_iff.mp (Real.exp_lt_exp.mp drop)
    have lower := right.trans decay.ge
    exact .step (ih b y (ha.trans hab.le) decay hy le_rfl) hab
      (order_cost_budget trial hm hu size ha hab.le upper cap pos lower)
      (order_loss_budget trial hA defect ha hab.le upper cap pos lower) advance small

theorem ladder_root {a b : ℝ} (hx : 0 ≤ x)
    (cuts : LadderCuts (|a|+|b|) (orderSize a b r) (|a| * orderAmp a b r) r 1 x) :
    RegularBall (ladderCenter a b) x := by
  obtain ⟨S,p,g,trial,start,size,defect⟩ := order_estimates a b r
  rw [ladderCenter,← start]
  exact chain_root trial (to_chain trial (by positivity) (order_size_pos ..)
    (mul_nonneg (abs_nonneg _) (order_amp_pos ..)) size defect cuts 0 x le_rfl
      (by simp) hx le_rfl)

theorem ladder_certified (K : ℕ) (R : ℝ) :
    ∃ a b x : ℝ, R ≤ a ∧ 0 < x ∧
      (∀ r ≤ K, ∀ y : ℝ, 0 ≤ y →
        ¬ LadderCuts (|a|+|b|) (orderSize a b r) (|a| * orderAmp a b r) r 1 y) ∧
      (∀ᶠ r in atTop, K < r ∧
        LadderCuts (|a|+|b|) (orderSize a b r) (|a| * orderAmp a b r) r 1 x ∧
        RegularBall (ladderCenter a b) x) ∧
      (∀ w : Wind, SpatialPerturbation x w →
        NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 b + w)) ∧
      AllCubic (ladderCenter a b) (ladderResponse a b) (|a|+|b|) |a*b| := by
  obtain ⟨M,cap⟩ := ((Set.finite_Iic K).image ladderThreshold).bddAbove
  let a := max R (max (15/2) M)
  let b := 1/a^2
  let x := Real.exp (-orderCeiling a b) / 2
  have large : 15/2 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hx : 0 < x := half_pos (Real.exp_pos _)
  have small : x < Real.exp (-orderCeiling a b) := half_lt_self (Real.exp_pos _)
  obtain ⟨big,high⟩ := ladder_edge large
  obtain ⟨regular,reject⟩ := ladder_region big (by rw [high]; norm_num) high.le
  refine ⟨a,b,x,le_max_left _ _,hx,?_,?_,regular x small,reject⟩
  · intro r hr y hy
    have wide : ladderThreshold r ≤ a := (cap ⟨r,hr,rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    exact ladder_reject (by linarith only [large]) wide hy
  filter_upwards [eventually_gt_atTop K,ladder_eventual a b hx.le small] with r hr cuts
  exact ⟨hr,cuts,ladder_root hx.le cuts⟩

end PeriodicFlow
