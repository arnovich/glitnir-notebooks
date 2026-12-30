import PeriodicFlow.Moment
import PeriodicFlow.ResidualFlux

/-! Exact spherical Fourier–Galerkin truncation on a closed interval.
The retained acceleration and the omitted residual split one and the
same nonlinear output. No extra bound on the omitted modes is assumed. -/
namespace PeriodicFlow
open Set MeasureTheory

/-- The state uses inverse-frequency coordinates. Both the initial data
and the entire forcing retain every mode up to and including the cutoff. -/
structure LogCut (N T : ℝ) (Z : Spectrum) (z g : ℝ → Spectrum) : Prop where
  path : ResidualPath T z g
  support : ∀ t ∈ Icc (0:ℝ) T, ∀ k, N < frequency k → z t k = 0
  init : ∀ k, z 0 k = if frequency k ≤ N then inverseWeight Z k else 0
  source : ∀ t ∈ Icc (0:ℝ) T, ∀ k, g t k =
    if frequency k ≤ N then flux refDirection (velocity frequency (z t)) k else 0

variable {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

/-- The tail and retained velocity share a single initial mass budget. -/
theorem LogCut.initial (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N) :
    mass (inverseWeight Z - z 0) + mass (velocity frequency (z 0)) / N ≤ mass Z / N := by
  let a := fun k => ‖(inverseWeight Z - z 0) k‖
  let b := fun k => ‖velocity frequency (z 0) k‖ / N
  have cmp (k : RefGrid) : a k + b k ≤ ‖Z k‖ / N := by
    simp only [a,b,Pi.sub_apply,velocity,cut.init]
    by_cases keep : frequency k ≤ N
    · rw [ite_eq_left keep,sub_self,norm_zero,zero_add,inverseWeight]
      by_cases zero : k = 0
      · simp [zero,data.mean]
      rw [frequency,smul_inv_smul₀ (mt (ref_length_zero k).mp zero)]
    rw [ite_eq_right keep,sub_zero,smul_zero,norm_zero,zero_div,add_zero,inverseWeight,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (frequency_nonneg _)),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hn (le_of_not_ge keep)
  have ss : Summable (fun k => ‖Z k‖ / N) := by
    simpa only [pow_zero,one_mul] using (data.rapid 0).div_const N
  have sa : Summable a := .of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hn.le)).trans (cmp k)) ss
  have sb : Summable b := .of_nonneg_of_le (fun _ => div_nonneg (norm_nonneg _) hn.le)
    (fun k => (le_add_of_nonneg_left (norm_nonneg _)).trans (cmp k)) ss
  have bound := (sa.add sb).tsum_le_tsum cmp ss
  rw [sa.tsum_add sb] at bound
  simpa only [a,b,tsum_div_const,mass] using bound

private theorem log_regular {u : ℝ → Spectrum} (h : Regular T u) (hn : 0 < N)
    (off : ∀ s ∈ Icc (0:ℝ) T, ∀ k, N < frequency k → u s k = 0) :
    Regular T (fun s => velocity frequency (u s)) := by
  obtain ⟨f,nn,ss,bound⟩ := h.dom
  refine ⟨fun k => (h.cont k).const_smul (frequency k),fun k => N * f k,
    fun k => mul_nonneg hn.le (nn k),ss.mul_left N,?_⟩
  intro s hs k
  rw [velocity,norm_smul,Real.norm_of_nonneg (frequency_nonneg _)]
  by_cases inside : frequency k ≤ N
  · exact mul_le_mul inside (bound s hs k) (norm_nonneg _) hn.le
  rw [off s hs k (lt_of_not_ge inside),norm_zero,mul_zero]
  exact mul_nonneg hn.le (nn k)

private theorem log_lap (cut : LogCut N T Z z g) (hn : 0 < N) :
    Regular T (fun s k => frequency k ^ 2 • velocity frequency (z s) k) := by
  have h := log_regular cut.path.lap hn (by
    intro s hs k hk
    simp [cut.support s hs k hk])
  convert h using 1
  funext s k
  exact smul_comm _ _ _

private theorem log_forcing (cut : LogCut N T Z z g) (hn : 0 < N) :
    Regular T (fun s => velocity frequency (g s)) := by
  apply log_regular cut.path.forcing hn
  intro s hs k hk
  rw [cut.source s hs k, ite_eq_right (not_le.mpr hk)]

private theorem log_young {M Y L : ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hi : Y^2 ≤ M * L) : M * Y ≤ L + M^2 * M / 4 := by
  rcases hm.eq_or_lt with h|h
  · rw [← h]
    simpa using hl
  apply le_of_mul_le_mul_left _ h
  linarith only [hi,sq_nonneg (M^2 - 2*Y)]

/-- Use only the output norm on the appropriate side of the cutoff. -/
private theorem log_split (cut : LogCut N T Z z g) (hn : 0 < N) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) T) :
    mass (velocity frequency (g s)) + N * mass (residualDefect (z s) (g s)) ≤
      drag frequency (velocity frequency (z s)) +
      mass (velocity frequency (z s))^2 * mass (velocity frequency (z s)) / 4 := by
  let v := velocity frequency (z s)
  have vs := cut.path.vel.series s hs
  have lap := summable_drag frequency _ (log_lap cut hn) s hs
  obtain ⟨weighted,interp⟩ := interpolate_modes frequency v frequency_nonneg vs lap
  have wy : Summable fun k => frequency k * ‖v k‖ := by
    simpa only [velocity,norm_smul,Real.norm_of_nonneg (frequency_nonneg _)] using weighted
  obtain ⟨sf,cap⟩ := moment_bound refDirection v frequency ref_direction_unit frequency_nonneg
    ref_length_add vs wy
  have est (k : RefGrid) : ‖velocity frequency (g s) k‖ +
      N * ‖residualDefect (z s) (g s) k‖ ≤ frequency k * ‖flux refDirection v k‖ := by
    rw [velocity,residualDefect,Pi.sub_apply,cut.source s hs k]
    by_cases keep : frequency k ≤ N
    · simp [ite_eq_left keep,v,norm_smul,Real.norm_of_nonneg (frequency_nonneg _)]
    rw [ite_eq_right keep,smul_zero,norm_zero,zero_add,sub_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge keep) (norm_nonneg _)
  have sum := (log_forcing cut hn).series s hs
  have tail := (cut.path.residual.series s hs).mul_left N
  simp only [flux_norm,bilinear] at est
  have bound := (sum.add tail).tsum_le_tsum est sf
  rw [sum.tsum_add tail,tsum_mul_left] at bound
  refine (bound.trans cap).trans (log_young (mass_nonneg _) (drag_nonneg _ _) ?_)
  have sq := pow_le_pow_left₀ (mass_nonneg _) interp 2
  rw [Real.sq_sqrt (mul_nonneg (mass_nonneg _) (drag_nonneg _ _))] at sq
  simpa only [mass,velocity,norm_smul,Real.norm_of_nonneg (frequency_nonneg _)] using sq

/-- Control both the normalized retained velocity budget and the time
integral of the entire omitted residual on each closed prefix. -/
theorem LogCut.balance (cut : LogCut N T Z z g) (hn : 0 < N) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) T) :
    mass (velocity frequency (z t)) / N + (∫ s in (0:ℝ)..t, mass (residualDefect (z s) (g s))) ≤
      mass (velocity frequency (z 0)) / N + ∫ s in (0:ℝ)..t,
        mass (velocity frequency (z s)) ^ 2 * (mass (velocity frequency (z s)) / N) / 4 := by
  let v := fun s => velocity frequency (z s)
  let f := fun s => velocity frequency (g s)
  have deriv (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
      HasDerivAt (fun x => v x k) (f s k - frequency k ^ 2 • v s k) s := by
    have d := (cut.path.eqn k s hs).const_smul (frequency k)
    rw [smul_sub,smul_comm (frequency k) (frequency k ^ 2)] at d
    exact d
  have force := log_forcing cut hn
  have lap := log_lap cut hn
  have bal := spectral_balance frequency v f cut.path.vel force lap deriv t ht
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have vel := cut.path.vel.total.mono sub
  have sf := (force.total.mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have sd := ((cut.path.residual.total.mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1).const_mul N
  have sl := ((continuous_drag frequency v lap).mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have sc := (((vel.pow 2).mul vel).div_const 4).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have bound := intervalIntegral.integral_mono_on ht.1 (sf.add sd) (sl.add sc)
    (fun s hs => log_split cut hn s (sub hs))
  rw [intervalIntegral.integral_add sf sd,intervalIntegral.integral_add sl sc,
    intervalIntegral.integral_const_mul] at bound
  simp_rw [← mul_div_assoc,div_right_comm _ N (4:ℝ)]
  rw [intervalIntegral.integral_div]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_add,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne',
    mul_div_cancel₀ _ hn.ne']
  simp only [Pi.mul_apply,Pi.pow_apply,v] at bound
  unfold v f at bal
  linarith only [bound,bal]

end PeriodicFlow
