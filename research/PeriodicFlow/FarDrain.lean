import PeriodicFlow.WeightedTime

/-! A necessary superquadratic lower bound for integrated palinstrophy.
At failure, on a budget crossing of size n/2 the energy lost tends to zero. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

def farDrain (N : ℝ) (z : ℝ → Spectrum) (T : ℝ) :=
  ∫ r in (0:ℝ)..T, residenceViscosity N z r

def farScale (Z : Spectrum) := 1 + 1000000 * mass Z^2

variable {n : ℕ} {Z : Spectrum} {T : ℝ} {z g : ℕ → ℝ → Spectrum}

theorem far_drain_nonneg (N : ℝ) (u : ℝ → Spectrum) (ht : 0 ≤ T) :
    0 ≤ farDrain N u T :=
  intervalIntegral.integral_nonneg ht fun _ _ => rise_viscosity_nonneg _ _ _

theorem far_product {u f : ℝ → Spectrum} (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : 0 ≤ T) :
    logBudget u T ^ 2 ≤ farScale Z * farDrain (2^n) u T := by
  have cmp := twice_product cut le_rfl ht le_rfl
  rw [show logBudget u 0 = 0 by simp [logBudget],
    show viscLoss (2^n) u 0 = 0 by simp [viscLoss],sub_zero,sub_zero] at cmp
  have energy := visc_loss_bound cut data (by positivity) (right_mem_Icc.mpr ht)
  have pay : 2000000 * viscLoss (2^n) u T ≤ farScale Z := by
    unfold farScale
    linarith only [energy]
  exact cmp.trans (mul_le_mul_of_nonneg_right pay (far_drain_nonneg (2^n) u ht))

theorem far_drain_obstruction (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n:ℝ)^2 < farDrain (2^n) (z n) T := by
  let L := 4 * (|K| + 1)
  have hl : 0 < L := by unfold L; positivity
  let ε := 1 / (4000000 * L)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [visc_cross cuts data ht fail,visc_tight cuts data ht he,
    eventually_gt_atTop (0:ℕ)] with n cross tiny big
  obtain ⟨s,t,hs,st,last,left,right⟩ := cross
  have loss := tiny s t hs st last left.ge right.le
  have high := twice_product (cuts n) hs st last
  rw [left,right,mul_right_comm] at high
  have nn : 0 ≤ (∫ r in s..t, residenceViscosity (2^n) (z n) r) :=
    intervalIntegral.integral_nonneg st fun _ _ => rise_viscosity_nonneg _ _ _
  have small : L * 2000000 * ε < 1 := by
    unfold ε
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hl]
  have hn : (0:ℝ) < n := by exact_mod_cast big
  have strict : L*((n:ℝ) - n/2)^2 < ∫ r in s..t, residenceViscosity (2^n) (z n) r := by
    have q := (mul_le_mul_of_nonneg_left loss
      (show 0 ≤ L * 2000000 by positivity)).trans_lt small
    have pos := nn.lt_of_ne (by
      intro eq
      rw [← eq, mul_zero, zero_mul] at high
      exact (sq_pos_of_pos (by linarith only [hn] : 0 < (n:ℝ)-n/2)).not_ge high)
    linarith only [mul_le_mul_of_nonneg_left high hl.le,mul_lt_mul_of_pos_right q pos]
  have sub := intervalIntegral.integral_mono_interval hs st last
    (ae_of_all _ fun r => rise_viscosity_nonneg (2^n) (z n) r)
    ((twice_visc_cont (cuts n)).intervalIntegrable_of_Icc ht.le (μ := volume))
  apply lt_of_lt_of_le _ sub
  unfold L at strict
  linarith only [strict, mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg (n:ℝ)),
    sq_nonneg (n:ℝ)]

/-- A single uniform bound serves all intervals, even when chosen after
examining the solution. A is fixed but its sign is unrestricted. -/
theorem far_weighted_bound (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T) (A : ℝ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      weightedWork (2^n) (z n) A s t ≤ C := by
  obtain ⟨B,h⟩ := tri_upper cuts data ht reg A
  refine ⟨Real.exp B * (mass Z^2/2),?_⟩
  filter_upwards [h] with n cap
  intro s t hs st last
  have d := (visc_rate_cont (cuts n)).intervalIntegrable_of_Icc (μ := volume) ht.le
  have c := (weighted_work_cont (cuts n) ht.le A).intervalIntegrable_of_Icc
    (μ := volume) ht.le
  have up := intervalIntegral.integral_mono_on ht.le c (d.const_mul (Real.exp B))
    (fun r mem => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (cap r mem))
        (visc_rate_nonneg _ _ _))
  rw [intervalIntegral.integral_const_mul] at up
  have energy : viscLoss (2^n) (z n) T ≤ mass Z^2/2 := by
    linarith only [visc_loss_bound (cuts n) data (by positivity) (right_mem_Icc.mpr ht.le)]
  exact (intervalIntegral.integral_mono_interval hs st last (Eventually.of_forall fun _ =>
    mul_nonneg (Real.exp_pos _).le (visc_rate_nonneg _ _ _)) c).trans
      (up.trans (mul_le_mul_of_nonneg_left energy (Real.exp_pos _).le))

end PeriodicFlow
