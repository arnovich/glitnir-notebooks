import PeriodicFlow.CrowdActive
import PeriodicFlow.EarlyGap

/-! On a smooth slab, the upper limit on the carrier length bounds the
number of active outputs at each source. A fourth moment of the normalized
state then controls the excess uniformly over all nonnegative allowances. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

def crowdCost (Z : Spectrum) (N B : ℝ) (u : ℝ → Spectrum) (t : ℝ) : ℝ :=
  crowdExcess N B (crowdActive Z (velocity frequency (u t))) (velocity frequency (u t))

theorem crowd_cost_int {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (B : ℝ) :
    IntervalIntegrable (crowdCost Z (2^n) B u) volume 0 T :=
  crowd_strong_int cut ht B (crowdRange Z) (1/32400)

def crowdReach (Z : Spectrum) := 1 + 1200 * crowdRemotePrice Z

theorem crowd_reach_one (Z : Spectrum) : 1 ≤ crowdReach Z :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (crowd_remote_nonneg Z))

/-- At each nonzero source the carrier ball fits inside radius R |q|².
The zero source has no admissible carrier. -/
theorem crowd_active_degree (N : ℝ) (Z V : Spectrum) (q : RefGrid) :
    crowdDegree N (crowdActive Z V) q ≤ 27 * crowdReach Z ^ 3 * frequency q ^ 6 := by
  by_cases zero : q = 0
  · subst q
    have off (k : RefGrid) : ¬ crowdActive Z V k 0 := by
      intro h
      have impossible := h.1.2.2
      simp only [frequency_zero,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] at impossible
      exact (sq_nonneg _).not_gt impossible
    simp [crowdDegree,off,frequency_zero]
  let S := (log_finite N).toFinset.filter fun k => crowdActive Z V k q
  have y : 1 ≤ frequency q := lattice_gap q zero
  have r := crowd_reach_one Z
  have scale := one_le_mul_of_one_le_of_one_le r y
  have radius := one_le_mul_of_one_le_of_one_le r (one_le_pow₀ (n := 2) y)
  have card : (S.card : ℝ) ≤ 27 * (crowdReach Z * frequency q ^ 2)^3 := by
    refine le_trans ?_ (annulus_inner_card radius (S.image (Equiv.subRight q)))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (Equiv.subRight q) _ (Equiv.subRight q).injective.injOn
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk,?_⟩
    have near : frequency (k-q)^2 < crowdReach Z * frequency q ^ 3 :=
      (Finset.mem_filter.mp hk).2.1.2.2
    apply le_of_sq_le_sq _ (zero_le_one.trans radius)
    refine near.le.trans ?_
    have nn := zero_le_one.trans r
    have pos := zero_le_one.trans y
    exact (le_mul_of_one_le_right (by positivity) scale).trans_eq (by ring)
  exact card.trans_eq (by ring)

private theorem active_cost {N T t B : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}
    (cut : LogCut N T Z u f) (ht : t ∈ Icc (0:ℝ) T) (hb : 0 ≤ B) :
    crowdCost Z N B u t ≤ 27 * crowdReach Z ^ 3 * peakMoment 4 (u t) ^ 2 := by
  let W : Spectrum := fun q => frequency q ^ 4 • u t q
  have norm (q : RefGrid) : ‖W q‖ = frequency q ^ 4 * ‖u t q‖ := by
    unfold W
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have sum : Summable fun q => ‖W q‖ := by
    apply summable_of_ne_finset_zero (s := (log_finite N).toFinset)
    intro k hk
    simp [norm,cut.support t ht k (lt_of_not_ge (fun h => hk ((log_finite N).mem_toFinset.mpr h)))]
  have mass_eq : mass W = peakMoment 4 (u t) := by simp only [mass,peakMoment,norm]
  have nn := zero_le_one.trans (crowd_reach_one Z)
  rw [← mass_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (visc_squares (log_finite N).toFinset sum)
    (by positivity : 0 ≤ 27 * crowdReach Z ^ 3))
  rw [crowdCost,crowdExcess,Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have log := Real.log_nonneg (show 1 ≤ 1 + frequency q^2 from
    le_add_of_nonneg_right (sq_nonneg _))
  have card := crowd_active_degree N Z (velocity frequency (u t)) q
  refine (mul_le_mul_of_nonneg_right (max_le (by positivity)
    ((sub_le_self _ (by positivity)).trans card)) (sq_nonneg _)).trans_eq ?_
  rw [norm,velocity,norm_smul,Real.norm_of_nonneg (frequency_nonneg _)]
  ring

theorem crowd_smooth {u f : ℕ → ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (reg : LogRegular Z T) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ B : ℝ, 0 ≤ B →
      crowdCost Z (2^n) B (u n) t ≤ C := by
  obtain ⟨K,budget⟩ := reg.bounded data ht
  obtain ⟨L,cap⟩ := early_gap_regular cuts data ht reg
  let M := 2 * peakMoment 4 (inverseWeight Z) + peakFactor 4 * L^4 * K
  refine ⟨27 * crowdReach Z ^ 3 * M^2,?_⟩
  filter_upwards [cap,(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop K] with n size high
  intro t mem B hb
  have bd := budget _ high
  rw [gal_budget_eq data (by positivity) ht.le (cuts n)] at bd
  have seed := peak_retained ((cuts n).shorten mem.2) data 4 (by positivity) le_rfl mem.1
    (fun s hs => size s ⟨hs.1,hs.2.trans mem.2⟩)
  have lower := mul_nonneg (by positivity : 0 ≤ ((2:ℝ)^n)^4)
    (band_seed_nonneg ((2:ℝ)^n) (2^n) Z (u n) mem.1)
  have bound : peakMoment 4 (u n t) ≤ M :=
    ((le_add_of_nonneg_right lower).trans seed).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((weighted_budget_mono (cuts n) mem).trans bd.2) (by unfold peakFactor; positivity)))
  have nn := zero_le_one.trans (crowd_reach_one Z)
  exact (active_cost (cuts n) mem hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (peak_moment_nonneg 4 _) bound 2) (by positivity))

end PeriodicFlow
