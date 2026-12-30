import PeriodicFlow.InitialSpectrum

/-! A finite collection of velocity fields supported on Laplacian eigenspaces.
Rates are squared frequencies and need not be distinct. -/
noncomputable section
namespace PeriodicFlow

variable {N : ℕ}

def shellHeat (d : Fin N → ℝ) (a : Fin N → Spectrum) (s : ℝ) : Spectrum :=
  ∑ i, heat (a i) (d i * s)

def shellBase (d : Fin N → ℝ) (a : Fin N → Spectrum) (s : ℝ) : Spectrum :=
  ∑ i, heat (inverseWeight (a i)) (d i * s)

def OnShell (d : Fin N → ℝ) (a : Fin N → Spectrum) : Prop :=
  ∀ i k, a i k ≠ 0 → frequency k ^ 2 = d i

variable {d : Fin N → ℝ} {a : Fin N → Spectrum}

theorem shell_velocity (hd : ∀ i, 0 < d i) (sa : OnShell d a) (s : ℝ) :
    velocity frequency (shellBase d a s) = shellHeat d a s := by
  funext k
  simp only [velocity, shellBase, shellHeat, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : a i k = 0
  · simp [heat, inverseWeight, h]
  have hk : frequency k ≠ 0 := by
    intro hz
    exact (hd i).ne (by simpa [hz] using sa i k h)
  rw [heat, heat, inverseWeight, smul_comm, smul_smul (frequency k), mul_inv_cancel₀ hk, one_smul]

theorem shell_initial (w : Spectrum) :
    inverseWeight ((∑ i, a i) + w) - shellBase d a 0 = inverseWeight w := by
  funext k
  simp only [inverseWeight, shellBase, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    heat, mul_zero, neg_zero, Real.exp_zero, one_smul, smul_add, Finset.smul_sum,
    add_sub_cancel_left]

private theorem shell_eigen (sa : OnShell d a) (i : Fin N) (s : ℝ) (k : RefGrid) :
    (frequency k ^ 2) • heat (inverseWeight (a i)) (d i * s) k =
      d i • heat (inverseWeight (a i)) (d i * s) k := by
  by_cases h : a i k = 0
  · simp [heat, inverseWeight, h]
  rw [sa i k h]

theorem shell_heat_deriv (sa : OnShell d a) (s : ℝ) (k : RefGrid) :
    HasDerivAt (fun t => shellBase d a t k) (-((frequency k ^ 2) • shellBase d a s k)) s := by
  simp only [shellBase, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (A := fun i t => heat (inverseWeight (a i)) (d i * t) k) ?_
  intro i _
  rw [shell_eigen sa]
  have calcD := (((hasDerivAt_id' s).const_mul (d i)).neg.exp).smul_const
    (inverseWeight (a i) k)
  simp only [Pi.neg_apply, mul_one, mul_neg, neg_smul] at calcD
  rw [mul_comm (Real.exp _) (d i), mul_smul] at calcD
  exact calcD

private theorem shell_scaled (hd : ∀ i, 0 < d i) (ha : ∀ i, Summable fun k => ‖a i k‖)
    (T : ℝ) (c : Fin N → ℝ) (u : Finset (Fin N)) :
    Regular T (fun s => ∑ i ∈ u, c i • heat (inverseWeight (a i)) (d i * s)) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => continuousOn_const, fun _ => 0, fun _ => le_rfl, summable_zero,
      fun _ _ _ => by simp⟩
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    refine Regular.add ?_ ih
    refine ⟨?_, fun k => ‖c i‖ * ‖a i k‖, fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _),
      (ha i).mul_left _, ?_⟩
    · intro k
      simp only [Pi.smul_apply, heat]
      have hc : Continuous (fun t : ℝ => Real.exp (-(d i * t))) := by fun_prop
      exact ((continuous_const (y := c i)).smul
        (hc.smul (continuous_const (y := inverseWeight (a i) k)))).continuousOn
    intro s hs k
    rw [Pi.smul_apply, norm_smul, heat, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (hd i).le hs.1)))).trans ?_
    by_cases hk : k = 0
    · simp [inverseWeight, hk, frequency_zero]
    rw [inverseWeight, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (frequency_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (lattice_gap k hk))

theorem shell_base_regular (hd : ∀ i, 0 < d i) (ha : ∀ i, Summable fun k => ‖a i k‖)
    (T : ℝ) : Regular T (shellBase d a) := by
  unfold shellBase
  simpa only [one_smul] using shell_scaled hd ha T (fun _ => 1) Finset.univ

theorem shell_lap_regular (hd : ∀ i, 0 < d i) (sa : OnShell d a)
    (ha : ∀ i, Summable fun k => ‖a i k‖) (T : ℝ) :
    Regular T (fun s k => (frequency k ^ 2) • shellBase d a s k) := by
  have eq : (fun s k => (frequency k ^ 2) • shellBase d a s k) =
      fun s => ∑ i, d i • heat (inverseWeight (a i)) (d i * s) := by
    funext s k
    simp only [shellBase, Finset.sum_apply, Finset.smul_sum, Pi.smul_apply, shell_eigen sa]
  rw [eq]
  exact shell_scaled hd ha T d Finset.univ

theorem shell_heat_integral (hd : ∀ i, 0 < d i) (sa : OnShell d a)
    (ha : ∀ i, Summable fun k => ‖a i k‖) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, drag frequency (shellBase d a s)) ≤ mass (shellBase d a 0) := by
  have zero : Regular t (fun _ => (0 : Spectrum)) :=
    ⟨fun _ => continuousOn_const, fun _ => 0, fun _ => le_rfl, summable_zero,
      fun _ _ _ => by simp⟩
  have bal := spectral_balance frequency _ _ (shell_base_regular hd ha t) zero
    (shell_lap_regular hd sa ha t) (fun k s _ => by
      rw [Pi.zero_apply, zero_sub]; exact shell_heat_deriv sa s k) t (Set.right_mem_Icc.mpr ht)
  have hz : mass (0 : Spectrum) = 0 := by simp [mass]
  simp only [hz, intervalIntegral.integral_zero, add_zero] at bal
  exact (le_add_of_nonneg_left (mass_nonneg _)).trans bal

end PeriodicFlow
