import PeriodicFlow.CrowdBudget
import PeriodicFlow.EarlyGap
import PeriodicFlow.FrequencySplit

/-! Regularity gives a uniform bound on the Fourier mass, hence a
cutoff-independent enstrophy coefficient in the signed work bound. -/
namespace PeriodicFlow
open Filter Set

variable {Z : Spectrum} {T : ℝ}

/-- Cauchy–Schwarz against the projected forcing, without a division by
either of the two dissipation rates. -/
theorem crowd_calm_square {n : ℕ} {u f : ℝ → Spectrum} {t : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : t ∈ Icc (0:ℝ) T) :
    residenceTransfer (2^n) u t ^ 2 ≤ residenceViscosity (2^n) u t *
      (logSize u t ^ 2 * viscRate (2^n) u t) := by
  let S := (log_finite ((2:ℝ)^n)).toFinset
  let V := velocity frequency (u t)
  let F := velocity frequency (flux refDirection V)
  have off (k : RefGrid) (hk : k ∉ S) : V k = 0 := by
    have out : (2:ℝ)^n < frequency k :=
      lt_of_not_ge (fun bad => hk ((log_finite _).mem_toFinset.mpr bad))
    simp [V,velocity,cut.support t ht k out]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (transit_flux S off)
    (rise_viscosity_nonneg _ _ _))
  change (∑ k ∈ S, frequency k ^ 2 * inner ℝ (V k) (F k)) ^ 2 ≤
    (∑ k ∈ S, frequency k ^ 4 * ‖V k‖ ^ 2) * ∑ k ∈ S, ‖F k‖ ^ 2
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
    (fun _ _ => sq_nonneg _) (fun k _ => ?_)
  rw [mul_pow,← sq_abs (inner ℝ _ _)]
  have bound := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (V k) (F k)) 2
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq (by ring)

variable {u f : ℕ → ℝ → Spectrum}

theorem crowd_calm_of_pay (rule : CrowdPayRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (reg : LogRegular Z T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      residenceTransfer (2^n) (u n) t ≤ (1/2)*residenceViscosity (2^n) (u n) t +
        C * viscRate (2^n) (u n) t := by
  obtain ⟨B,cap⟩ := early_gap_regular cuts data ht reg
  refine ⟨B^2/2,by positivity,?_⟩
  filter_upwards [cap] with n bounded
  intro t mem
  have hn := visc_rate_nonneg ((2:ℝ)^n) (u n) t
  have hp := rise_viscosity_nonneg ((2:ℝ)^n) (u n) t
  have size := pow_le_pow_left₀ (mass_nonneg _) (bounded t mem) 2
  have sq := (crowd_calm_square (cuts n) mem).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right size hn) hp)
  have pay := rule _ _ _ (B^2/4) hn hp (by positivity) (sq.trans_eq (by ring))
  linarith only [pay]

/-- The same nonnegative coefficient serves every time at every sufficiently
large cutoff when the smooth solution continues past T. -/
theorem crowd_calm (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (reg : LogRegular Z T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      residenceTransfer (2^n) (u n) t ≤ (1/2)*residenceViscosity (2^n) (u n) t +
        C * viscRate (2^n) (u n) t :=
  crowd_calm_of_pay crowd_pay_rule cuts data ht reg

end PeriodicFlow
