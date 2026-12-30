import PeriodicFlow.LogBarrier
import PeriodicFlow.Galerkin
import PeriodicFlow.LogError
import PeriodicFlow.ResidualExistence

/-! Any true solution prefix is controlled by one exact Galerkin path.
This supplies the uniform local existence bound that constructs the rest
of the solution. No solution through the target time is assumed. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def logBudget (z : ℝ → Spectrum) (T : ℝ) := ∫ s in (0:ℝ)..T, logSize z s ^ 2

def logThreshold (N R : ℝ) := 4*Real.log (N/R) - 2 + 2*R/N

variable {N T R S : ℝ} {Z : Spectrum} {u z g : ℝ → Spectrum}

theorem LogCut.control (cut : LogCut N T Z z g) (data : PhysicalData Z) (pos : 0 < R)
    (cap : mass Z ≤ R) (large : R < N) (pass : logBudget z T < logThreshold N R)
    (hu : Evolution refDirection frequency S u) (init : u 0 = inverseWeight Z) (le : S ≤ T)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : logTotal u z N t < 1 := by
  have hn := pos.trans large
  have hs := ht.1.trans ht.2
  have hz := cut.path.restrict le
  have start : logTotal u z N 0 ≤ R / N := by
    unfold logTotal logSize
    rw [init]
    exact (cut.initial data hn).trans (div_le_div_of_nonneg_right cap hn.le)
  have size : ContinuousOn (logSize z) (Icc 0 T) := cut.path.vel.total
  have cost : logBudget z S ≤ logBudget z T :=
    intervalIntegral.integral_mono_interval le_rfl hs le
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((size.pow 2).intervalIntegrable_of_Icc (hs.trans le))
  refine log_barrier (K := fun s => logSize z s ^ 2) hs (div_pos pos hn)
    ((div_lt_one hn).mpr large) (log_total_cont hu hz) (hz.vel.total.pow 2)
    (fun s _ => ⟨add_nonneg (mass_nonneg _) (div_nonneg (mass_nonneg _) hn.le),sq_nonneg _⟩)
    start ?_ ?_ t ht
  · intro r hr guard
    have err := log_error hu hz hr hn guard
    have gal := cut.balance hn r ⟨hr.1,hr.2.trans le⟩
    unfold logTotal logSize at err start ⊢
    linarith only [start,err,gal]
  rw [one_div,inv_div,← mul_div_assoc]
  exact cost.trans_lt pass

theorem LogCut.reach (cut : LogCut N T Z z g) (data : PhysicalData Z) (pos : 0 < R)
    (cap : mass Z ≤ R) (large : R < N) (ht : 0 ≤ T)
    (pass : logBudget z T < logThreshold N R) :
    ∃ u, Segment refDirection frequency T u ∧ u 0 = inverseWeight Z := by
  have ha : PhysicalData (inverseWeight Z) := inverse_data (x := mass (inverseWeight Z))
    ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
  let a := inverseWeight Z
  let b := fun s => mass (residualDefect (z s) (g s)) +
    mass (velocity frequency (z s))^2 + drag frequency (z s)/4
  let Y := 4 * (mass (a - z 0) + ∫ s in (0:ℝ)..T, b s)
  have cb : ContinuousOn b (Icc 0 T) := (cut.path.residual.total.add
    (cut.path.vel.total.pow 2)).add ((continuous_drag frequency _ cut.path.lap).div_const 4)
  have nn (s : ℝ) : 0 ≤ b s :=
    add_nonneg (add_nonneg (mass_nonneg _) (sq_nonneg _))
      (div_nonneg (drag_nonneg _ _) (by norm_num))
  apply finite_restart ha.rapid ht
  refine ⟨mass (velocity frequency a) * Real.exp Y,mul_nonneg (mass_nonneg _)
    (Real.exp_pos _).le,?_⟩
  intro S u hST hu init t mem
  have near (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : mass (u s - z s) ≤ 1 := by
    have est := cut.control data pos cap large pass hu init hST s ⟨hs.1,hs.2.trans mem.2⟩
    exact (le_add_of_nonneg_right (div_nonneg (mass_nonneg _) (pos.trans large).le)).trans est.le
  have bd := log_drag hu (cut.path.restrict hST) mem near
  have cmp : (∫ s in (0:ℝ)..t, b s) ≤ ∫ s in (0:ℝ)..T, b s :=
    intervalIntegral.integral_mono_interval le_rfl mem.1 (mem.2.trans hST)
      (Filter.Eventually.of_forall nn) (cb.intervalIntegrable_of_Icc ht)
  refine (amplitude_bound ref_direction_unit frequency_nonneg ref_length_add hu t mem).trans ?_
  rw [init] at bd ⊢
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (bd.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl cmp) (by norm_num)))) (mass_nonneg _)

theorem LogCut.extend (cut : LogCut N T Z z g) (data : PhysicalData Z) (pos : 0 < R)
    (cap : mass Z ≤ R) (large : R < N) (ht : 0 < T)
    (pass : logBudget z T < logThreshold N R) :
    ∃ S > T, ∃ u, Segment refDirection frequency S u ∧ u 0 = inverseWeight Z := by
  obtain ⟨u,seg,start⟩ := cut.reach data pos cap large ht.le pass
  have smooth := seg.smooth.atTime frequency_nonneg T (right_mem_Icc.mpr ht.le)
  obtain ⟨hd,size⟩ := window_spec (mass_nonneg (velocity frequency (u T)))
  obtain ⟨v,next,initial⟩ := launch (u T) _ smooth hd size
  obtain ⟨w,whole,init⟩ := glue_segments ref_direction_unit ht hd seg next initial.symm
  exact ⟨_,lt_add_of_pos_right _ hd,w,whole,init.trans start⟩

end PeriodicFlow
