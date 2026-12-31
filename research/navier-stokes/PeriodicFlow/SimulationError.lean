import PeriodicFlow.ShellCriterion

/-! A priori error estimates for the finite heat reference. The comparison
runs against a full Fourier trajectory and accounts for both the omitted
initial perturbation and the accumulated nonlinear forcing. -/

namespace PeriodicFlow
open Set MeasureTheory

private theorem envelope_error_prefix {x T seed costCap : ℝ} {F S q y h : ℝ → ℝ}
    (cf : Continuous F) (cs : Continuous S) (hf : ∀ s, 0 ≤ F s)
    (force : x + (∫ s in (0 : ℝ)..T, F s) ≤ seed)
    (budget : ∀ t, (∫ s in (0 : ℝ)..t, S s ^ 2 / 2) ≤ costCap)
    (ok : seed * Real.exp costCap < 1)
    (cq : ContinuousOn q (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (ch : ContinuousOn h (Icc 0 T)) (hq : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ q s)
    (hy : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ y s) (h0 : q 0 ≤ x)
    (step : ∀ t ∈ Icc (0 : ℝ) T, q t + (∫ s in (0 : ℝ)..t, y s) ≤
      q 0 + (∫ s in (0 : ℝ)..t, h s))
    (cost : ∀ s ∈ Icc (0 : ℝ) T, h s ≤ F s +
      S s * Real.sqrt (q s * y s) + q s / 2 * y s)
    (ht : 0 ≤ T) :
    q T ≤ (x + ∫ s in (0 : ℝ)..T, F s) * Real.exp (∫ s in (0 : ℝ)..T, S s ^ 2 / 2) := by
  let k := fun s => S s ^ 2 / 2
  have ck : Continuous k := by unfold k; fun_prop
  have hk (s : ℝ) : 0 ≤ k s := div_nonneg (sq_nonneg _) (by norm_num)
  let a := x + ∫ s in (0 : ℝ)..T, F s
  have upto (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) T) : x + (∫ s in (0 : ℝ)..t, F s) ≤ a :=
    add_le_add le_rfl (intervalIntegral.integral_mono_interval le_rfl ht'.1 ht'.2
      (Filter.Eventually.of_forall hf) (cf.intervalIntegrable 0 T))
  have start : q 0 ≤ a := h0.trans (by simpa using upto 0 (left_mem_Icc.mpr ht))
  have ha := (hq 0 (left_mem_Icc.mpr ht)).trans start
  have cap : 0 ≤ costCap := by simpa using budget 0
  have safe : a * Real.exp costCap < 1 :=
    (mul_le_mul_of_nonneg_right force (Real.exp_pos _).le).trans_lt ok
  have balance := envelope_balance cf cs upto cq cy ch hq hy h0 step cost
  have improve (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) T)
      (guard : ∀ s ∈ Icc (0 : ℝ) t, q s ≤ 1) :
      q t ≤ a + ∫ s in (0 : ℝ)..t, k s * q s := by
    simpa only [sub_self, zero_div, zero_mul, add_zero, k] using balance t ht' 1 guard
  have bound := dual_barrier ha cap cq ck hk budget start safe improve
  refine integral_comparison ha ht cq ck.continuousOn (fun s _ => hk s) ?_
  intro t ht'
  exact improve t ht' fun s hs => (bound s ⟨hs.1, hs.2.trans ht'.2⟩).trans safe.le

variable {N : ℕ} {a : Fin N → Spectrum} {d L : Fin N → ℝ} {B : Fin N → Fin N → ℝ}
  {w : Spectrum} {x : ℝ} (hd : ∀ i, 0 < d i) (da : ∀ i, PhysicalData (a i))
  (sa : OnShell d a) (ml : ∀ i, mass (a i) ≤ L i)
  (mb : ∀ i j, mass (bilinear refDirection (a i) (a j)) ≤ B i j)
  (hw : Perturbation x w) (ok : shellSeed d B x * Real.exp (shellCost d L) < 1)
  {u : ℝ → Spectrum} (hu : ClassFlow 0 ((∑ i, a i) + w) u)

include hd da sa ml mb hw ok hu

/-- The error budget uses only the forcing and squared size accumulated by time t. -/
theorem simulation_error_prefix (t : ℝ) (ht : 0 ≤ t) :
    mass (shellError u d a t) ≤ (x + ∫ s in (0 : ℝ)..t, shellForce d B s) *
      Real.exp (∫ s in (0 : ℝ)..t, shellSize d L s ^ 2 / 2) := by
  have ha (i : Fin N) : Summable fun k => ‖a i k‖ := by
    simpa only [pow_zero, one_mul] using (da i).rapid 0
  have hl (i : Fin N) := (mass_nonneg _).trans (ml i)
  have hb (i j : Fin N) := (mass_nonneg _).trans (mb i j)
  have ev := (hu.global.2.1 t ht).evolution ref_direction_unit frequency_nonneg ref_length_add
  have he : Regular t (shellError u d a) := ev.reg.sub (shell_base_regular hd ha t)
  have lap := shell_error_lap ev hd sa ha
  have hf := ev.vel.accel refDirection ref_direction_unit
  have init : mass (shellError u d a 0) ≤ x := by
    rw [shellError, hu.global.1, zero_add, shell_initial]
    exact hw.small
  have step := spectral_balance frequency _ _ he hf lap (shell_error_deriv ev sa)
  have positive (s : ℝ) : 0 ≤ shellForce d B s :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hb i j) (Real.exp_pos _).le
  refine envelope_error_prefix (by unfold shellForce; fun_prop) (by unfold shellSize; fun_prop)
    positive (add_le_add le_rfl (shell_force_bound hd hb t)) (shell_cost_bound hd hl)
    ok he.total (continuous_drag frequency _ lap) hf.total
    (fun _ _ => mass_nonneg _) (fun _ _ => drag_nonneg _ _) init step ?_ ht
  intro s hs
  have eq : shellHeat d a s + velocity frequency (shellError u d a s) =
      velocity frequency (u s) := by
    rw [← shell_velocity hd sa]
    funext k
    simp only [Pi.add_apply, velocity, shellError, Pi.sub_apply, smul_sub, add_sub_cancel]
  have h := shell_flux_bound d ha ml mb s (shellError u d a s) (he.series s hs)
    (summable_drag frequency _ lap s hs)
  rwa [eq] at h

/-- A common error radius for the entire forward trajectory. -/
theorem simulation_error (t : ℝ) (ht : 0 ≤ t) :
    mass (shellError u d a t) ≤ shellSeed d B x * Real.exp (shellCost d L) := by
  have hl (i : Fin N) := (mass_nonneg _).trans (ml i)
  have hb (i j : Fin N) := (mass_nonneg _).trans (mb i j)
  have seed : 0 ≤ shellSeed d B x := by
    have force := add_le_add (le_refl x) (shell_force_bound hd hb 0)
    exact ((mass_nonneg _).trans hw.small).trans (by simpa [shellSeed] using force)
  refine (simulation_error_prefix hd da sa ml mb hw ok hu t ht).trans ?_
  exact mul_le_mul (add_le_add le_rfl (shell_force_bound hd hb t))
    (Real.exp_le_exp.mpr (shell_cost_bound hd hl t)) (Real.exp_pos _).le seed

omit ml mb hw ok in
private theorem mode_from_mass (t : ℝ) (ht : 0 ≤ t) (k : RefGrid) {R : ℝ}
    (bound : mass (shellError u d a t) ≤ R) :
    ‖velocity frequency (u t) k - shellHeat d a t k‖ ≤ frequency k * R := by
  have ha (i : Fin N) : Summable fun k => ‖a i k‖ := by
    simpa only [pow_zero, one_mul] using (da i).rapid 0
  have he : Regular t (shellError u d a) :=
    (hu.global.2.1 t ht).smooth.base.sub (shell_base_regular hd ha t)
  have coeff := (he.series t (right_mem_Icc.mpr ht)).le_tsum k (fun _ _ => norm_nonneg _)
  rw [← shell_velocity hd sa, velocity, velocity, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (frequency_nonneg _)]
  exact mul_le_mul_of_nonneg_left (coeff.trans bound) (frequency_nonneg _)

/-- Undo the inverse frequency weight for an individual velocity coefficient. -/
theorem simulation_mode (t : ℝ) (ht : 0 ≤ t) (k : RefGrid) :
    ‖velocity frequency (u t) k - shellHeat d a t k‖ ≤
      frequency k * (shellSeed d B x * Real.exp (shellCost d L)) :=
  mode_from_mass hd da sa hu t ht k (simulation_error hd da sa ml mb hw ok hu t ht)

/-- Time-dependent version, valid also for the mean and at time zero. -/
theorem simulation_mode_prefix (t : ℝ) (ht : 0 ≤ t) (k : RefGrid) :
    ‖velocity frequency (u t) k - shellHeat d a t k‖ ≤ frequency k *
      ((x + ∫ s in (0 : ℝ)..t, shellForce d B s) *
        Real.exp (∫ s in (0 : ℝ)..t, shellSize d L s ^ 2 / 2)) :=
  mode_from_mass hd da sa hu t ht k (simulation_error_prefix hd da sa ml mb hw ok hu t ht)

end PeriodicFlow
