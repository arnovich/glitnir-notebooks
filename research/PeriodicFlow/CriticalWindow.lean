import PeriodicFlow.CriticalBand
import PeriodicFlow.TerminalWindow

/-! Spectral consequence of a nonvanishing terminal correction. The
frequency band and the averaging window use the same accumulated drain. -/
noncomputable section
namespace PeriodicFlow
open Filter

/-- Mean squared homogeneous H^(1/2) seminorm in a moving frequency band,
evaluated on the last inverse-drain-squared window. -/
def criticalMean (u : ℕ → ℝ → Spectrum) (T a b : ℝ) (n : ℕ) :=
  let P := farDrain (2^n) (u n) T
  P^2 * ∫ r in (T - P⁻¹ ^ 2)..T,
    criticalBand (2^n) (a * Real.sqrt P) (b * P) (u n) r

theorem critical_band_edges {c M : ℝ} (hc : 0 < c) (hm : 0 ≤ M) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a^2*M^2 + 1/b^2 ≤ c/2 := by
  let a := Real.sqrt c / (2*(M+1))
  let b := 2 / Real.sqrt c
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a,b,ha,hb,?_⟩
  have low : a*M ≤ Real.sqrt c/2 := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [Real.sqrt_nonneg c]
  have high : 1/b^2 = c/4 := by
    unfold b
    rw [div_pow, Real.sq_sqrt hc.le]
    field_simp
    norm_num
  have h := pow_le_pow_left₀ (mul_nonneg ha.le hm) low 2
  rw [mul_pow a M, div_pow (Real.sqrt c) 2, Real.sq_sqrt hc.le] at h
  linarith only [h,high]

private theorem critical_window_cost {P a b c M I J : ℝ} (hp : 0 < P) (hb : 0 < b)
    (edges : a^2*M^2 + 1/b^2 ≤ c/2) (low : c * P⁻¹ ≤ J)
    (split : J ≤ P⁻¹ ^ 2 * (a * Real.sqrt P)^2 * M^2 +
      b * P * I + P / (b * P)^2) :
    c / (2*b) ≤ P^2 * I := by
  have h := mul_le_mul_of_nonneg_left (low.trans split) hp.le
  rw [mul_pow a, Real.sq_sqrt hp.le] at h
  have scale : c ≤ a^2*M^2 + b*(P^2*I) + 1/b^2 := by
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [scale,edges]

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

/-- If the ratio misses one, fixed positive constants give a band
(a√P,bP] whose mean critical mass stays positive on an infinite subsequence. -/
theorem first_critical_concentration (rule : CubicBarrier)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ ∃ᶠ n in atTop,
      c ≤ criticalMean u (firstObstruction Z) a b n := by
  obtain ⟨c,hc,often⟩ := first_transfer_cost cuts data ht fail rule bad
  obtain ⟨a,b,ha,hb,edges⟩ := critical_band_edges hc (mass_nonneg Z)
  have last := (first_obstruction_spec cuts data ht fail).2.1
  refine ⟨a,b,c/(2*b),ha,hb,by positivity,
    (often.and_eventually (first_window_fits cuts data ht fail)).mono ?_⟩
  rintro n ⟨lower,hp,fit,wide⟩
  let P := farDrain (2^n) (u n) (firstObstruction Z)
  have pos : 0 < P := inv_pos.mp hp
  have split := critical_band_split ((cuts n).shorten last) data
    (sub_nonneg.mpr fit) (sub_le_self _ (sq_nonneg _))
    (show 0 ≤ a * Real.sqrt P by positivity) (show 0 < b*P by positivity)
  rw [sub_sub_cancel] at split
  exact critical_window_cost pos hb edges (lower P⁻¹ hp fit wide) split

/-- Vanishing of those band averages suffices for convergence at the
first obstruction itself. No estimate at a later time is required. -/
theorem first_transfer_of_critical_decay (rule : CubicBarrier)
    (decay : ∀ a b : ℝ, 0 < a → 0 < b →
      Tendsto (criticalMean u (firstObstruction Z) a b) atTop (nhds 0)) :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) := by
  by_contra bad
  obtain ⟨a,b,c,ha,hb,hc,often⟩ := first_critical_concentration cuts data ht fail rule bad
  obtain ⟨_,large,small⟩ := (often.and_eventually
    ((decay a b ha hb).eventually (gt_mem_nhds hc))).exists
  exact large.not_gt small

end PeriodicFlow
