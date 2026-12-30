import PeriodicFlow.LogObstruction
import PeriodicFlow.SecondFlux

/-! Second-moment control of a spherical Galerkin cutoff. Each omitted mode
pays at least the squared cutoff weight, both initially and in the flux. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

private theorem second_cut_budget {A B : Spectrum} (hn : 0 < N)
    (proj : ∀ k, B k = if frequency k ≤ N then A k else 0)
    (sum : Summable fun k => frequency k ^ 2 * ‖A k‖) :
    drag frequency B + N^2 * mass (A - B) ≤ drag frequency A := by
  let a := fun k => frequency k ^ 2 * ‖B k‖
  let b := fun k => N^2 * ‖(A - B) k‖
  have cmp (k : RefGrid) : a k + b k ≤ frequency k ^ 2 * ‖A k‖ := by
    simp only [a,b,Pi.sub_apply,proj]
    by_cases keep : frequency k ≤ N
    · simp [keep]
    simp only [ite_eq_right keep,norm_zero,mul_zero,zero_add,sub_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le (le_of_not_ge keep) 2)
      (norm_nonneg _)
  have ha (k : RefGrid) : 0 ≤ a k := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hb (k : RefGrid) : 0 ≤ b k := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have sa : Summable a := .of_nonneg_of_le ha
    (fun k => (le_add_of_nonneg_right (hb k)).trans (cmp k)) sum
  have sb : Summable b := .of_nonneg_of_le hb
    (fun k => (le_add_of_nonneg_left (ha k)).trans (cmp k)) sum
  have bound := (sa.add sb).tsum_le_tsum cmp sum
  rw [sa.tsum_add sb] at bound
  simpa only [a,b,tsum_mul_left,drag,mass] using bound

/-- The initial discrepancy and retained second moment share one data budget. -/
theorem LogCut.second_initial (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N) :
    mass (inverseWeight Z - z 0) + drag frequency (z 0) / N^2 ≤
      mass (velocity frequency Z) / N^2 := by
  have eq (k : RefGrid) : frequency k ^ 2 * ‖inverseWeight Z k‖ =
      ‖velocity frequency Z k‖ := by
    rw [inverseWeight,velocity,norm_smul,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (frequency_nonneg _)),
      Real.norm_of_nonneg (frequency_nonneg _),sq,mul_assoc]
    by_cases zero : frequency k = 0
    · simp [zero]
    rw [mul_inv_cancel_left₀ zero]
  have sum : Summable fun k => frequency k ^ 2 * ‖inverseWeight Z k‖ := by
    simp_rw [eq,velocity,norm_smul,Real.norm_of_nonneg (frequency_nonneg _)]
    simpa only [pow_one] using data.rapid 1
  have bound := second_cut_budget hn cut.init sum
  simp_rw [drag,eq] at bound
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 hn.ne'),mul_div_cancel₀ _ (pow_ne_zero 2 hn.ne'),
    add_comm]
  exact bound

private noncomputable def secondWeight (A : Spectrum) : Spectrum :=
  fun k => frequency k ^ 2 • A k

private theorem mass_second (A : Spectrum) : mass (secondWeight A) = drag frequency A := by
  simp only [mass,secondWeight,drag,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]

private theorem second_lap (cut : LogCut N T Z z g) :
    Regular T (fun s k => frequency k ^ 2 • secondWeight (z s) k) := by
  apply log_regular_on (N := N) (fun k => (cut.path.lap.cont k).const_smul (frequency k ^ 2))
  intro s hs k hk
  simp [cut.support s hs k hk]

/-- The extra moment in the flux is absorbed by the diffusion of the
weighted state, leaving the same quarter coefficient as for velocity. -/
private theorem second_split (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
    drag frequency (g s) + N^2 * mass (residualDefect (z s) (g s)) ≤
      drag frequency (secondWeight (z s)) + logSize z s ^ 2 * drag frequency (z s) / 4 := by
  obtain ⟨sum,cap⟩ := second_flux (cut.physical data hn s hs)
  refine ((second_cut_budget hn (cut.source s hs) sum).trans cap).trans ?_
  have eq : drag frequency (velocity frequency (z s)) =
      mass (velocity frequency (secondWeight (z s))) := by
    rw [← mass_second]
    congr 1
    funext k
    exact smul_comm _ _ _
  rw [eq,← mass_second (z s)]
  have lap := summable_drag frequency (fun r => secondWeight (z r)) (second_lap cut) s hs
  have interp := (interpolate_modes frequency (secondWeight (z s)) frequency_nonneg
    (cut.path.lap.series s hs) lap).2
  refine (mul_le_mul_of_nonneg_left interp (mass_nonneg _)).trans ?_
  have young := mixed_term (logSize z s / 2) 0 (mass_nonneg (secondWeight (z s)))
    (drag_nonneg frequency (secondWeight (z s)))
  simp only [neg_zero,mul_zero,Real.exp_zero,mul_one] at young
  unfold logSize at young ⊢
  linarith only [young]

/-- The normalized second moment and integrated omitted residual satisfy
a common balance on every closed prefix of the cutoff path. -/
theorem LogCut.second_balance (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    drag frequency (z t) / N^2 + (∫ s in (0:ℝ)..t, mass (residualDefect (z s) (g s))) ≤
      drag frequency (z 0) / N^2 + ∫ s in (0:ℝ)..t,
        logSize z s ^ 2 * (drag frequency (z s) / N^2) / 4 := by
  have force : Regular T (fun s => secondWeight (g s)) := by
    apply log_regular_on (N := N) (fun k => (cut.path.forcing.cont k).const_smul (frequency k ^ 2))
    intro s hs k hk
    rw [Pi.smul_apply,cut.source s hs k,ite_eq_right (not_le.mpr hk),smul_zero]
  have deriv (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
      HasDerivAt (fun x => secondWeight (z x) k)
        (secondWeight (g s) k - frequency k ^ 2 • secondWeight (z s) k) s := by
    have d := (cut.path.eqn k s hs).const_smul (frequency k ^ 2)
    rw [smul_sub] at d
    exact d
  have bal := spectral_balance frequency (fun s => secondWeight (z s))
    (fun s => secondWeight (g s)) cut.path.lap force (second_lap cut) deriv t ht
  simp_rw [mass_second] at bal
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have vel : ContinuousOn (logSize z) (Icc 0 t) := cut.path.vel.total.mono sub
  have wt := (continuous_drag frequency z cut.path.lap).mono sub
  have sf := ((continuous_drag frequency g force).mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have sd := ((cut.path.residual.total.mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1).const_mul (N^2)
  have sl := ((continuous_drag frequency (fun s => secondWeight (z s))
    (second_lap cut)).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have sc := (((vel.pow 2).mul wt).div_const 4).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have bound := intervalIntegral.integral_mono_on ht.1 (sf.add sd) (sl.add sc)
    (fun s hs => second_split cut data hn s (sub hs))
  rw [intervalIntegral.integral_add sf sd,intervalIntegral.integral_add sl sc,
    intervalIntegral.integral_const_mul] at bound
  simp_rw [← mul_div_assoc,div_right_comm _ (N^2) (4:ℝ)]
  rw [intervalIntegral.integral_div]
  have pos := sq_pos_of_pos hn
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add,mul_add,mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne',
    mul_div_cancel₀ _ pos.ne']
  simp only [Pi.mul_apply,Pi.pow_apply] at bound
  linarith only [bound,bal]

end PeriodicFlow
