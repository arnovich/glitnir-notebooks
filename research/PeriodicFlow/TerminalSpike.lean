import PeriodicFlow.FrequencySplit
import PeriodicFlow.ResidenceFlux

/-! A lower bound for dissipation in a window ending at a large enstrophy
reading. The comparison uses a quotient that is regular even at zero. -/
namespace PeriodicFlow
open Set MeasureTheory

/-- Sign of the numerator after differentiating D²/(1+10⁶(t-s)D²).
Here d is enstrophy, f is signed transfer, p is palinstrophy, q is the
Fourier estimate for the forcing, and w is elapsed time. -/
def CubicBarrier : Prop :=
  ∀ d f p q w : ℝ, 0 ≤ d → 2*f ≤ p + q → q ≤ p + 500000*d^2*d →
    let v := 2*(f-p)
    2*d*v*(1 + 1000000*w*d^2) - d^2*(1000000*d^2 + 1000000*w*(2*d*v)) ≤ 0

theorem cubic_barrier : CubicBarrier := by
  intro d f p q w hd flux scale
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left flux hd, mul_le_mul_of_nonneg_left scale hd]

variable {n : ℕ} {T s b : ℝ} {Z : Spectrum} {u g : ℝ → Spectrum}

private theorem terminal_flux (cut : LogCut (2^n) T Z u g) (ht : s ∈ Icc (0:ℝ) T) :
    2 * residenceTransfer (2^n) u s ≤ residenceViscosity (2^n) u s +
      logSize u s ^ 2 * viscRate (2^n) u s := by
  let S := (log_finite (2^n)).toFinset
  let V := velocity frequency (u s)
  let F := velocity frequency (flux refDirection V)
  have off (k : RefGrid) (hk : k ∉ S) : V k = 0 := by
    have out := lt_of_not_ge (fun h : frequency k ≤ 2^n => hk ((log_finite _).mem_toFinset.mpr h))
    simp [V, velocity, cut.support s ht k out]
  refine le_trans ?_ (add_le_add (le_refl _) (transit_flux S off))
  change 2 * (∑ k ∈ S, frequency k ^ 2 * inner ℝ (V k) (F k)) ≤
    (∑ k ∈ S, frequency k ^ 4 * ‖V k‖ ^ 2) + ∑ k ∈ S, ‖F k‖ ^ 2
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm (V k) (F k))
    (sq_nonneg (frequency k)), sq_nonneg (frequency k ^ 2 * ‖V k‖ - ‖F k‖)]

/-- Backward propagation of any terminal reading to all earlier times. -/
theorem terminal_sq (rule : CubicBarrier) (cut : LogCut (2^n) T Z u g)
    (hs : 0 ≤ s) (st : s ≤ T) :
    viscRate (2^n) u T ^ 2 ≤
      (1 + 1000000*(T-s)*viscRate (2^n) u T ^ 2) * viscRate (2^n) u s ^ 2 := by
  let D := viscRate (2^n) u
  let B := fun r => 1 + 1000000 * (r-s) * D r ^ 2
  let A := fun r => D r ^ 2 / B r
  have pos (r : ℝ) (hr : r ∈ Icc s T) : 0 < B r := by
    have h := sub_nonneg.mpr hr.1
    unfold B
    positivity
  have cd := ((visc_rate_cont cut).mono (Icc_subset_Icc hs le_rfl)).pow 2
  have cb : ContinuousOn B (Icc s T) :=
    continuousOn_const.add ((continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)).mul cd)
  have ca : ContinuousOn A (Icc s T) := cd.div cb fun r hr => (pos r hr).ne'
  have slope (r : ℝ) (hr : r ∈ Ioo s T) : DifferentiableAt ℝ A r ∧ deriv A r ≤ 0 := by
    have inside : r ∈ Ioo (0:ℝ) T := ⟨hs.trans_lt hr.1, hr.2⟩
    have mem := Ioo_subset_Icc_self inside
    have dd := (residence_deriv cut inside).fun_pow 2
    have db := ((((hasDerivAt_id' r).sub_const s).const_mul 1000000).fun_mul dd).const_add 1
    have da := dd.fun_div db (pos r (Ioo_subset_Icc_self hr)).ne'
    refine ⟨da.differentiableAt, ?_⟩
    unfold A B D
    rw [da.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hd := visc_rate_nonneg ((2:ℝ)^n) u r
    have step := rule _ _ _ _ (r-s) hd (terminal_flux cut mem) (rise_absorb cut mem hd)
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    exact step
  have dec : AntitoneOn A (Icc s T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ca
    · rw [interior_Icc]
      exact fun r hr => (slope r hr).1.differentiableWithinAt
    rw [interior_Icc]
    exact fun r hr => (slope r hr).2
  have key := dec (left_mem_Icc.mpr st) (right_mem_Icc.mpr st) st
  have h : B s = 1 := by simp [B]
  unfold A at key
  rw [h, div_one, div_le_iff₀ (pos T (right_mem_Icc.mpr st)), mul_comm] at key
  exact key

theorem terminal_persistence (rule : CubicBarrier) (cut : LogCut (2^n) T Z u g)
    (hs : 0 ≤ s) (st : s ≤ T) :
    viscRate (2^n) u T ≤
      (1 + 1000 * Real.sqrt (T-s) * viscRate (2^n) u T) * viscRate (2^n) u s := by
  have ht := visc_rate_nonneg ((2:ℝ)^n) u T
  have h := visc_rate_nonneg ((2:ℝ)^n) u s
  apply (sq_le_sq₀ ht (by positivity)).mp
  rw [mul_pow]
  refine (terminal_sq rule cut hs st).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have a := Real.sq_sqrt (sub_nonneg.mpr st)
  linarith only [mul_nonneg (Real.sqrt_nonneg (T-s)) ht,
    congrArg (fun x => x * viscRate (2^n) u T ^ 2) a]

/-- Every window of length b² carries a compulsory kinetic energy loss. -/
theorem terminal_cost (rule : CubicBarrier) (cut : LogCut (2^n) T Z u g)
    (hb : 0 < b) (fit : b^2 ≤ T) :
    b^2 * viscRate (2^n) u T ≤
      (1 + 1000*b*viscRate (2^n) u T) *
        (viscLoss (2^n) u T - viscLoss (2^n) u (T-b^2)) := by
  have hs := sub_nonneg.mpr fit
  have st := sub_le_self T (sq_nonneg b)
  have cont := (visc_rate_cont cut).mono (Icc_subset_Icc hs (le_refl T))
  have integ := cont.intervalIntegrable_of_Icc (μ := volume) st
  let c := 1 + 1000*b*viscRate (2^n) u T
  have bound (r : ℝ) (hr : r ∈ Icc (T-b^2) T) :
      viscRate (2^n) u T ≤ c * viscRate (2^n) u r := by
    have small : Real.sqrt (T-r) ≤ b := Real.sqrt_le_iff.mpr ⟨hb.le, by linarith only [hr.1]⟩
    refine (terminal_persistence rule cut (hs.trans hr.1) hr.2).trans ?_
    have ht := visc_rate_nonneg ((2:ℝ)^n) u T
    have hn := visc_rate_nonneg ((2:ℝ)^n) u r
    unfold c
    gcongr
  have cost := intervalIntegral.integral_mono_on st intervalIntegrable_const
    (integ.const_mul c) bound
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    smul_eq_mul, sub_sub_cancel, ← visc_loss_eq cut hs st le_rfl] at cost
  exact cost

end PeriodicFlow
