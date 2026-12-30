import PeriodicFlow.MomentComparison

/-! A strict test leaves room to charge some positive fraction of the
integrated discrepancy. This bounds all higher budgets at once. -/
namespace PeriodicFlow
open Filter Set
open scoped Topology

variable {N T R : ℝ} {Z : Spectrum}

private theorem second_margin {B : ℝ} (hn : 0 < N) (hr : 0 < R)
    (large : R < N^2) (pass : B < logThreshold (N^2) R) :
    ∃ c : ℝ, 0 < c ∧ (1+2*c)*R < N^2 ∧ B < logThreshold (N^2) ((1+2*c)*R) := by
  let r := fun c : ℝ => (1+2*c)*R
  have cr : ContinuousAt r 0 := by unfold r; fun_prop
  have pos : 0 < r 0 := by simpa [r] using hr
  have ct : ContinuousAt (fun c => logThreshold (N^2) (r c)) 0 := by
    unfold logThreshold
    have nz : N^2/r 0 ≠ 0 := (div_pos (sq_pos_of_pos hn) pos).ne'
    have nr := pos.ne'
    fun_prop (disch := assumption)
  have f : ∀ᶠ c in 𝓝[>] (0:ℝ), r c < N^2 :=
    cr.continuousWithinAt.eventually_lt_const (by simpa [r] using large)
  have g : ∀ᶠ c in 𝓝[>] (0:ℝ), B < logThreshold (N^2) (r c) :=
    ct.continuousWithinAt.eventually_const_lt (by simpa [r] using pass)
  obtain ⟨c,ok,good,positive⟩ := (f.and (g.and eventually_mem_nhdsWithin)).exists
  exact ⟨c,positive,ok,good⟩

theorem second_continue (data : PhysicalData Z) (ht : 0 < T) (hn : 0 < N)
    (hr : 0 < R) (cap : mass (velocity frequency Z) ≤ R)
    (large : R < N^2) (pass : galBudgetAt Z N T < logThreshold (N^2) R) :
    LogRegular Z T := by
  obtain ⟨z,g,low⟩ := log_exists data hn ht.le
  rw [gal_budget_eq data hn ht.le low] at pass
  obtain ⟨c,hc,room,ok⟩ := second_margin hn hr large pass
  let A := mass Z + 1
  have ha : 0 < A := add_pos_of_nonneg_of_pos (mass_nonneg _) zero_lt_one
  let L := 2 * logBudget z T + 2 / ((1+2*c)*c)
  obtain ⟨K,big,nested,above⟩ := ((eventually_gt_atTop A).and ((eventually_ge_atTop N).and
    (Real.tendsto_log_atTop.eventually_gt_atTop ((L+2)/4 + Real.log A)))).exists
  have hk := hn.trans_le nested
  obtain ⟨u,f,high⟩ := log_exists data hk ht.le
  have cmp := compare_moment low high data ht.le hn nested hr cap hc room ok
  have gap := (lt_div_iff₀' (by positivity : 0 < (1+2*c)*c)).mpr cmp
  have bound : logBudget u T ≤ L := by
    unfold L
    rw [show 2 / ((1+2*c)*c) = 2 * (1 / ((1+2*c)*c)) by ring]
    linarith only [gap,band_square_step low high ht.le (by norm_num : (0:ℝ) < 1/2)]
  apply high.continuePast data ht ha (le_add_of_nonneg_right zero_le_one) big
  rw [logThreshold,Real.log_div hk.ne' ha.ne']
  linarith only [bound,above,show 0 ≤ 2*A/K by positivity]

theorem second_obstruction (data : PhysicalData Z) (ht : 0 < T) (hn : 0 < N)
    (hr : 0 < R) (cap : mass (velocity frequency Z) ≤ R)
    (large : R < N^2) (fail : ¬ LogRegular Z T) :
    logThreshold (N^2) R ≤ galBudgetAt Z N T :=
  le_of_not_gt fun pass => fail (second_continue data ht hn hr cap large pass)

end PeriodicFlow
