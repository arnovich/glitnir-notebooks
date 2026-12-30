import PeriodicFlow.LogControl
import PeriodicFlow.LogDecay
import PeriodicFlow.LogGlue

/-! A cut has a solution on every finite interval. The local existence
window can depend on the cutoff. The kinetic identity makes it uniform
along that one Galerkin trajectory. -/
noncomputable section
namespace PeriodicFlow
open Set

variable {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

private def cutCap (N : ℝ) (Z : Spectrum) :=
  ((log_finite N).toFinset.card : ℝ) * (logKinetic N Z + 1)

private theorem cut_cap (cut : LogCut N T Z z g) (data : PhysicalData Z)
    (hn : 0 < N) (ht : 0 ≤ T) : mass (velocity frequency (z T)) ≤ cutCap N Z := by
  let S := (log_finite N).toFinset
  let v := velocity frequency (z T)
  have he := right_mem_Icc.mpr ht
  have off : ∀ k ∉ S, ‖v k‖ = 0 := by
    intro k hk
    have out : N < frequency k := lt_of_not_ge (fun h => hk ((log_finite N).mem_toFinset.mpr h))
    simp [v,velocity,cut.support T he k out]
  change mass v ≤ (S.card:ℝ) * (logKinetic N Z + 1)
  rw [mass,tsum_eq_sum off,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun k hk => ?_
  have one : ‖v k‖^2 ≤ logKinetic N v :=
    Finset.single_le_sum (f := fun p => ‖v p‖^2) (fun _ _ => sq_nonneg _) hk
  nlinarith only [one.trans (cut.decay data hn T he),sq_nonneg (‖v k‖-1)]

theorem log_exists (data : PhysicalData Z) (hn : 0 < N) (_ht : 0 ≤ T) :
    ∃ z g, LogCut N T Z z g := by
  let B := max (mass Z) (cutCap N Z)
  let D := window B
  obtain ⟨pos,size⟩ := window_spec (show 0 ≤ B from (mass_nonneg _).trans (le_max_left _ _))
  have step (W : Spectrum) (hw : PhysicalData W) (cap : mass W ≤ B) :
      ∃ z g, LogCut N D W z g :=
    log_local hw hn pos.le ((mul_le_mul_of_nonneg_left (add_le_add_left cap 1)
      (Real.sqrt_nonneg _)).trans size)
  have many (n : ℕ) : ∃ z g, LogCut N (n * D + D) Z z g := by
    induction n with
    | zero => simpa using step Z data (le_max_left _ _)
    | succ n ih =>
      obtain ⟨z,g,cut⟩ := ih
      have hp : 0 < n * D + D := add_pos_of_nonneg_of_pos
        (mul_nonneg (Nat.cast_nonneg _) pos.le) pos
      have endData := cut.physical data hn _ (right_mem_Icc.mpr hp.le)
      obtain ⟨w,f,other⟩ := step _ endData ((cut_cap cut data hn hp.le).trans (le_max_right _ _))
      simpa only [Nat.cast_succ,add_mul,one_mul] using cut.glue other hn hp pos
  obtain ⟨z,g,cut⟩ := many ⌊T/D⌋₊
  have reach := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one (T/D))
  rw [add_mul,one_mul] at reach
  exact ⟨z,g,cut.shorten reach.le⟩

/-- Totalize at invalid parameters. The theorem below identifies the value
with the integral on every exact path at an admissible cutoff. -/
def galBudgetAt (Z : Spectrum) (N T : ℝ) : ℝ := by
  classical
  exact if h : ∃ z g, LogCut N T Z z g then logBudget h.choose T else 0

theorem gal_budget_eq (data : PhysicalData Z) (hn : 0 < N) (ht : 0 ≤ T)
    (cut : LogCut N T Z z g) : galBudgetAt Z N T = logBudget z T := by
  have ex := log_exists data hn ht
  rw [galBudgetAt,dite_eq_left ex]
  obtain ⟨_,first⟩ := ex.choose_spec
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  dsimp only [logSize]
  rw [first.unique cut hn hs]

end PeriodicFlow
