import PeriodicFlow.ShellControl
import PeriodicFlow.ShellFlux

/-! Dissipation and amplitude bounds for a finite sum of heat flows. -/

noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

variable {N : ℕ}

def shellError (u : ℝ → Spectrum) (d : Fin N → ℝ) (a : Fin N → Spectrum) :=
  fun s => u s - shellBase d a s

variable {a : Fin N → Spectrum} {d : Fin N → ℝ} {u : ℝ → Spectrum} {T : ℝ}

theorem shell_error_lap (hu : Evolution refDirection frequency T u)
    (hd : ∀ i, 0 < d i) (sa : OnShell d a) (ha : ∀ i, Summable fun k => ‖a i k‖) :
    Regular T (fun s k => (frequency k ^ 2) • shellError u d a s k) := by
  simp only [shellError, Pi.sub_apply, smul_sub]
  exact hu.lap.sub (shell_lap_regular hd sa ha T)

theorem shell_error_deriv (hu : Evolution refDirection frequency T u)
    (sa : OnShell d a)
    (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun t => shellError u d a t k)
      (flux refDirection (velocity frequency (u s)) k -
        (frequency k ^ 2) • shellError u d a s k) s := by
  convert (hu.eqn k s hs).sub (shell_heat_deriv sa s k) using 1
  · rfl
  simp only [shellError, Pi.sub_apply, smul_sub]
  abel

theorem shell_full_drag (hu : Evolution refDirection frequency T u)
    (hd : ∀ i, 0 < d i) (sa : OnShell d a) (ha : ∀ i, Summable fun k => ‖a i k‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, drag frequency (u s)) ≤ mass (shellBase d a 0) +
      ∫ s in (0 : ℝ)..t, drag frequency (shellError u d a s) := by
  have base := shell_lap_regular hd sa ha T
  have err := shell_error_lap hu hd sa ha
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have ib := ((continuous_drag frequency _ base).mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have ie := ((continuous_drag frequency _ err).mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have cmp : (∫ s in (0 : ℝ)..t, drag frequency (u s)) ≤
      ∫ s in (0 : ℝ)..t, drag frequency (shellBase d a s) +
        drag frequency (shellError u d a s) := by
    refine intervalIntegral.integral_mono_on ht.1
      (((continuous_drag frequency _ hu.lap).mono sub).intervalIntegrable_of_Icc ht.1)
      (ib.add ie) ?_
    intro s hs
    have est := (mass_add _ _ (base.series s (sub hs)) (err.series s (sub hs))).2
    have eq : (fun k => (frequency k ^ 2) • shellBase d a s k) +
        (fun k => (frequency k ^ 2) • shellError u d a s k) =
        fun k => (frequency k ^ 2) • u s k := by
      funext k
      simp only [Pi.add_apply, shellError, Pi.sub_apply, smul_sub, add_sub_cancel]
    rw [eq] at est
    simpa only [drag, mass, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] using est
  rw [intervalIntegral.integral_add ib ie] at cmp
  exact cmp.trans (add_le_add_left (shell_heat_integral hd sa ha t ht.1) _)

/-- One bound on the velocity mass works on every solution interval. -/
theorem shell_amplitude {z : Spectrum} {L : Fin N → ℝ} {B : Fin N → Fin N → ℝ} {x : ℝ}
    (hd : ∀ i, 0 < d i) (sa : OnShell d a) (ha : ∀ i, Summable fun k => ‖a i k‖)
    (ml : ∀ i, mass (a i) ≤ L i)
    (mb : ∀ i j, mass (bilinear refDirection (a i) (a j)) ≤ B i j)
    (hx : mass (z - shellBase d a 0) ≤ x)
    (ok : shellSeed d B x * Real.exp (shellCost d L) < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ) (u : ℝ → Spectrum), Evolution refDirection frequency T u →
      u 0 = z → ∀ t ∈ Icc (0 : ℝ) T, mass (velocity frequency (u t)) ≤ K := by
  obtain ⟨D, bound⟩ := shell_control hd (fun i => (mass_nonneg _).trans (ml i))
    (fun i j => (mass_nonneg _).trans (mb i j)) ((mass_nonneg _).trans hx) ok
  refine ⟨mass (velocity frequency z) * Real.exp (mass (shellBase d a 0) + D),
    mul_nonneg (mass_nonneg _) (Real.exp_pos _).le, ?_⟩
  intro T u hu h0 t ht
  have he : Regular T (shellError u d a) := hu.reg.sub (shell_base_regular hd ha T)
  have lap := shell_error_lap hu hd sa ha
  have hf := hu.vel.accel refDirection ref_direction_unit
  have init : mass (shellError u d a 0) ≤ x := by rw [shellError, h0]; exact hx
  have step := spectral_balance frequency _ _ he hf lap (shell_error_deriv hu sa)
  have hy : (∫ s in (0 : ℝ)..t, drag frequency (shellError u d a s)) ≤ D := by
    refine bound T _ _ _ he.total (continuous_drag frequency _ lap) hf.total
      (fun _ _ => mass_nonneg _) (fun _ _ => drag_nonneg _ _) init step ?_ t ht
    intro s hs
    have eq : shellHeat d a s + velocity frequency (shellError u d a s) =
        velocity frequency (u s) := by
      rw [← shell_velocity hd sa]
      funext k
      simp only [Pi.add_apply, velocity, shellError, Pi.sub_apply, smul_sub, add_sub_cancel]
    have h := shell_flux_bound d ha ml mb s (shellError u d a s) (he.series s hs)
      (summable_drag frequency _ lap s hs)
    rwa [eq] at h
  refine (amplitude_bound ref_direction_unit frequency_nonneg ref_length_add hu t ht).trans ?_
  rw [h0]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((shell_full_drag hu hd sa ha t ht).trans (add_le_add_right hy _))) (mass_nonneg _)

end PeriodicFlow
