import PeriodicFlow.AnnulusPair
import PeriodicFlow.TriadPass

/-! An altitude bound on active input pairs, uniform in time.
The kinetic energy controls the convolution at each output, so the
octave test uses only these bounds and the initial energy. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

/-- The output need not be active. A different input pair may attain
the bound at each time. -/
def TriadSupport (N : ℝ) (u : ℝ → Spectrum) (T R : ℝ) (b : RefGrid → ℝ) : Prop :=
  ∀ k ∈ (log_finite N).toFinset, R < frequency k ∧ frequency k ≤ 2*R →
    0 ≤ b k ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ q ∈ (log_finite N).toFinset,
      velocity frequency (u t) (k-q) ≠ 0 → velocity frequency (u t) q ≠ 0 →
        triadAltitude k q ≤ b k

def triadSupportCost (N R E : ℝ) (b : RefGrid → ℝ) :=
  ∑ k ∈ (log_finite N).toFinset with R < frequency k ∧ frequency k ≤ 2*R,
    (b k * E)^2 / frequency k

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T W R t E : ℝ}
    {b : RefGrid → ℝ} {k : RefGrid}

theorem triad_input_support (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hE : logKinetic (2^n) Z ≤ E) (ht : t ∈ Icc (0:ℝ) T)
    (support : TriadSupport (2^n) u T R b) (hk : k ∈ (log_finite (2^n)).toFinset)
    (band : R < frequency k ∧ frequency k ≤ 2*R) :
    triadInput (2^n) (velocity frequency (u t)) k ≤ b k * E := by
  let S := (log_finite (2^n)).toFinset
  let v := velocity frequency (u t)
  have off (p : RefGrid) (hp : p ∉ S) : v p = 0 := by
    have above : (2:ℝ)^n < frequency p :=
      lt_of_not_ge (fun h => hp ((log_finite _).mem_toFinset.mpr h))
    simp [v,velocity,cut.support t ht p above]
  have energy : (∑ q ∈ S, ‖v q‖^2) ≤ E := (cut.decay data (by positivity) t ht).trans hE
  have en : 0 ≤ E := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans energy
  have shift : (∑ q ∈ S, ‖v (k-q)‖^2) ≤ E := by
    exact (annulus_shift off (energy.trans_eq (Real.sq_sqrt en).symm)
      (Equiv.subLeft k)).trans_eq (Real.sq_sqrt en)
  have pairs : (∑ q ∈ S, ‖v (k-q)‖ * ‖v q‖) ≤ E := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) en).mp
    rw [sq E]
    exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun q => ‖v (k-q)‖) (fun q => ‖v q‖)).trans
      (mul_le_mul shift energy (Finset.sum_nonneg fun _ _ => sq_nonneg _) en)
  obtain ⟨hb,alt⟩ := support k hk band
  refine le_trans ?_ (mul_le_mul_of_nonneg_left pairs hb)
  rw [triadInput,Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  by_cases hp : velocity frequency (u t) (k-q) = 0
  · simp [v,hp]
  by_cases hz : velocity frequency (u t) q = 0
  · simp [v,hz]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (alt t ht q hq hp hz) (by positivity)

theorem triad_load_support (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hE : logKinetic (2^n) Z ≤ E) (ht : t ∈ Icc (0:ℝ) T)
    (support : TriadSupport (2^n) u T R b) :
    triadLoad (2^n) u R t ≤ triadSupportCost (2^n) R E b := by
  rw [triadLoad,triadSupportCost,Finset.sum_filter]
  refine Finset.sum_le_sum fun k hk => ?_
  split
  · rename_i band
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (triad_input_nonneg _ _ _)
      (triad_input_support cut data hE ht support hk band) 2) (frequency_nonneg _)
  exact le_rfl

/-- The energy cap can be the exact projected initial kinetic energy. -/
theorem triad_support_test_of_energy (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hw : 0 < W) (hE : logKinetic (2^n) Z ≤ E)
    (budget : ∀ j ∈ octaveGrid (Real.sqrt W) (((4*mass Z^2+1)*W)/(32*octaveFloor)),
      let R := 2^j*Real.sqrt W
      ∃ b, TriadSupport (2^n) u T R b ∧
        triadSupportCost (2^n) R E b < octaveFloor/2*R^2) :
    TriadTest Z (2^n) u T W := by
  intro j hj R
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨b,support,cap⟩ := budget j hj
  intro x y hx xy hy len
  have sub : Icc x y ⊆ Icc (0:ℝ) T := Icc_subset_Icc hx hy
  have i := ((triad_load_cont cut R).mono sub).intervalIntegrable_of_Icc (μ := volume) xy.le
  have c : IntervalIntegrable (fun _ => triadSupportCost (2^n) R E b) volume x y :=
    intervalIntegrable_const
  have work := intervalIntegral.integral_mono_on xy.le i c
    (fun _ mem => triad_load_support cut data hE (sub mem) support)
  rw [intervalIntegral.integral_const,smul_eq_mul] at work
  refine work.trans_lt ((mul_lt_mul_of_pos_left cap (sub_pos.mpr xy)).trans_le ?_)
  have floor := octave_floor_pos
  refine (mul_le_mul_of_nonneg_right len (by positivity : 0 ≤ octaveFloor/2*R^2)).trans_eq ?_
  change 1/R^2 * (octaveFloor/2*R^2) = octaveFloor/2
  field_simp

/-- A cutoff-independent energy cap follows from the initial Fourier mass. -/
theorem triad_support_test (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hw : 0 < W)
    (budget : ∀ j ∈ octaveGrid (Real.sqrt W) (((4*mass Z^2+1)*W)/(32*octaveFloor)),
      let R := 2^j*Real.sqrt W
      ∃ b, TriadSupport (2^n) u T R b ∧
        triadSupportCost (2^n) R (mass Z^2) b < octaveFloor/2*R^2) :
    TriadTest Z (2^n) u T W :=
  triad_support_test_of_energy cut data hw (visc_squares _ (by simpa using data.rapid 0)) budget

end PeriodicFlow
