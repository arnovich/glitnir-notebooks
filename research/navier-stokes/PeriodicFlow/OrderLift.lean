import PeriodicFlow.FiniteSupport

/-! The zero-initial-value heat response on a finite support. Lifting a velocity
source bounded by the r-th power of 1 - exp(-t) gains the next power with a
factor 1/(r+1), uniformly over all nonzero lattice frequencies. -/
noncomputable section
namespace PeriodicFlow
open MeasureTheory

def orderLift (g : ℝ → Spectrum) (t : ℝ) (k : RefGrid) : RefSpace :=
  Real.exp (-(frequency k ^ 2) * t) •
    ∫ s in (0:ℝ)..t, Real.exp (frequency k ^ 2 * s) • g s k

theorem order_zero (g : ℝ → Spectrum) : orderLift g 0 = 0 := by
  funext k
  simp [orderLift]

variable {S : Finset RefGrid} {g : ℝ → Spectrum}

private theorem lift_deriv (cont : ∀ k, Continuous (fun t => g t k)) (k : RefGrid) (t : ℝ) :
    HasDerivAt (fun s => orderLift g s k)
      (g t k - (frequency k ^ 2) • orderLift g t k) t := by
  let f := fun s => Real.exp (frequency k ^ 2 * s) • g s k
  have cf : Continuous f := (continuous_const.mul continuous_id).rexp.smul (cont k)
  have hf := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
    (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have he : HasDerivAt (fun s => Real.exp (-(frequency k ^ 2) * s))
      (Real.exp (-(frequency k ^ 2) * t) * -(frequency k ^ 2)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-(frequency k ^ 2))).exp
  have cancel : Real.exp (-(frequency k ^ 2) * t) • f t = g t k := by
    unfold f
    rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
  have result := he.smul hf
  simp only [cancel, mul_neg, neg_smul, mul_comm _ (frequency k ^ 2), mul_smul,
    ← sub_eq_add_neg] at result
  exact result

theorem order_trial (supp : ∀ t k, k ∉ S → g t k = 0)
    (cont : ∀ k, Continuous (fun t => g t k)) : FiniteTrial S (orderLift g) g := by
  refine ⟨?_, supp, ?_, cont, lift_deriv cont⟩
  · intro t k hk
    simp [orderLift, fun s => supp s k hk]
  intro k
  exact continuous_iff_continuousAt.mpr fun t => (lift_deriv cont k t).continuousAt

theorem order_component (cont : ∀ k, Continuous (fun t => g t k)) {k : RefGrid} {j : Fin 3}
    (off : ∀ t, g t k j = 0) (t : ℝ) : orderLift g t k j = 0 := by
  let f := fun s => Real.exp (frequency k ^ 2 * s) • g s k
  have cf : Continuous f := (continuous_const.mul continuous_id).rexp.smul (cont k)
  have zero (s : ℝ) : EuclideanSpace.proj j (f s) = 0 := by
    change (f s) j = 0
    simp [f, PiLp.smul_apply, off]
  rw [orderLift, PiLp.smul_apply]
  change _ • EuclideanSpace.proj j (∫ s in (0:ℝ)..t, f s) = (0:ℂ)
  rw [← (EuclideanSpace.proj j).intervalIntegral_comp_comm (cf.intervalIntegrable 0 t)]
  simp [zero]

private theorem lift_mode (cont : ∀ k, Continuous (fun t => g t k)) {t : ℝ}
    (ht : 0 ≤ t) (k : RefGrid) :
    ‖velocity frequency (orderLift g t) k‖ ≤
      ∫ s in (0:ℝ)..t, Real.exp (-t) * Real.exp s * ‖velocity frequency (g s) k‖ := by
  by_cases hk : k = 0
  · simp [velocity, hk, frequency_zero]
  have gap : 1 ≤ frequency k := lattice_gap k hk
  have hsq : 1 ≤ frequency k ^ 2 := one_le_pow₀ gap
  let v := fun s => velocity frequency (g s) k
  have cv : Continuous v := (cont k).const_smul (frequency k)
  have eq : velocity frequency (orderLift g t) k =
      ∫ s in (0:ℝ)..t, Real.exp (-(frequency k ^ 2) * (t-s)) • v s := by
    rw [velocity, orderLift, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [v, velocity]
    rw [smul_comm (frequency k), smul_comm (frequency k) (Real.exp (frequency k ^ 2 * s)),
      smul_smul, ← Real.exp_add]
    ring_nf
  rw [eq]
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  apply intervalIntegral.integral_mono_on ht
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold v at cv; fun_prop) _ _)
  intro s hs
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hs.2)]

private theorem lift_scalar (A : ℝ) (r : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t, Real.exp (-t) * Real.exp s *
      (A * Real.exp (-s)^2 * (1-Real.exp (-s))^r)) =
      A/((r:ℝ)+1) * Real.exp (-t)*(1-Real.exp (-t))^(r+1) := by
  have deriv (s : ℝ) :
      HasDerivAt (fun x => A/((r:ℝ)+1) * Real.exp (-t)*(1-Real.exp (-x))^(r+1))
        (Real.exp (-t) * Real.exp s * (A * Real.exp (-s)^2 * (1-Real.exp (-s))^r)) s := by
    have d := (((hasDerivAt_id' s).neg.exp.const_sub 1).pow (r+1)).const_mul
      (A/((r:ℝ)+1) * Real.exp (-t))
    convert d using 1
    simp only [Pi.neg_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_neg, mul_one, neg_neg, Real.exp_neg]
    have h : Real.exp s ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem order_mass {A : ℝ} {r : ℕ} (supp : ∀ t k, k ∉ S → g t k = 0)
    (cont : ∀ k, Continuous (fun t => g t k)) (_ha : 0 ≤ A)
    (bound : ∀ s : ℝ, 0 ≤ s →
      mass (velocity frequency (g s)) ≤ A * Real.exp (-s)^2 * (1-Real.exp (-s))^r)
    (t : ℝ) (ht : 0 ≤ t) :
    mass (velocity frequency (orderLift g t)) ≤
      A/((r:ℝ)+1) * Real.exp (-t)*(1-Real.exp (-t))^(r+1) := by
  have cv (k : RefGrid) : Continuous (fun s => velocity frequency (g s) k) :=
    (cont k).const_smul (frequency k)
  have size (s : ℝ) : mass (velocity frequency (g s)) =
      ∑ k ∈ S, ‖velocity frequency (g s) k‖ :=
    tsum_eq_sum fun k hk => by simp [velocity, supp s k hk]
  rw [(order_trial supp cont).size, ← lift_scalar]
  refine (Finset.sum_le_sum (s := S) (fun k _ => lift_mode cont ht k)).trans ?_
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro s hs
    rw [← Finset.mul_sum, ← size]
    exact mul_le_mul_of_nonneg_left (bound s hs.1) (by positivity)
  intro k _
  apply Continuous.intervalIntegrable
  fun_prop

end PeriodicFlow
