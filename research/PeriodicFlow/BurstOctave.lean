import PeriodicFlow.BurstLoss
import PeriodicFlow.CriticalBand

/-! A bound on each of finitely many dyadic bands forces a lower bound
on palinstrophy spent over the crossing. The geometric sum introduces
no factor counting the number of octaves. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t A L B : ℝ}

private def lowEnstrophy (N R : ℝ) (u : ℝ → Spectrum) (r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    if frequency k ≤ R then frequency k^2 * ‖velocity frequency (u r) k‖^2 else 0

private theorem octave_base (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (L : ℝ) :
    lowEnstrophy (2^n) L u t ≤ L^2*mass Z^2 := by
  have cap : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  have e := (cut.decay data (by positivity) t ht).trans cap
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (sq_nonneg L))
  unfold lowEnstrophy logKinetic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frequency_nonneg k) h 2) (sq_nonneg _)
  positivity

private theorem octave_step (N : ℝ) (u : ℝ → Spectrum) (r : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    lowEnstrophy N (2*R) u r ≤ lowEnstrophy N R u r + 2*R * criticalBand N R (2*R) u r := by
  unfold lowEnstrophy criticalBand
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases lo : frequency k ≤ R
  · have hi : frequency k ≤ 2*R := by linarith
    simp [lo,hi,not_lt.mpr lo]
  by_cases hi : frequency k ≤ 2*R
  · rw [ite_eq_left hi, ite_eq_right lo, ite_eq_left ⟨lt_of_not_ge lo,hi⟩, zero_add,
      sq (frequency k), mul_assoc]
    have hn := frequency_nonneg k
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  simp [hi,lo]

private theorem octave_tail (N : ℝ) (u : ℝ → Spectrum) (r : ℝ) {R : ℝ} (hr : 0 < R) :
    R^2*viscRate N u r ≤ R^2*lowEnstrophy N R u r + residenceViscosity N u r := by
  unfold viscRate lowEnstrophy residenceViscosity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hi : frequency k ≤ R
  · rw [ite_eq_left hi]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hi,mul_zero,zero_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (lt_of_not_ge hi).le 2)
    (by positivity)).trans_eq ?_
  ring

private theorem octave_select (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hl : 0 < L) (hb : 0 < B) (ha : 0 < A)
    (cap : ∀ m : ℕ, 32*B*(2^m*L) < A → criticalBand (2^n) (2^m*L) (2*(2^m*L)) u t ≤ B) :
    ∃ R : ℝ, 0 < R ∧ A ≤ 32*B*R ∧ lowEnstrophy (2^n) R u t ≤ L^2*mass Z^2 + A/8 := by
  have base := octave_base cut data ht L
  have cover : ∃ m : ℕ, A ≤ 32*B*(2^m*L) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A/(32*B*L)) (by norm_num : (1:ℝ) < 2)
    rw [div_lt_iff₀ (by positivity)] at hm
    exact ⟨m, by linarith only [hm]⟩
  let m := Nat.find cover
  have top : A ≤ 32*B*(2^m*L) := Nat.find_spec cover
  have below (i : ℕ) (hi : i < m) : 32*B*(2^i*L) < A :=
    lt_of_not_ge (Nat.find_min cover hi)
  have total (i : ℕ) (hi : i ≤ m) :
      lowEnstrophy (2^n) (2^i*L) u t ≤ L^2*mass Z^2 + 2*(2^i*L)*B := by
    induction i with
    | zero =>
      rw [pow_zero,one_mul]
      exact base.trans (le_add_of_nonneg_right (by positivity))
    | succ i ih =>
      have step := octave_step (2^n) u t (show 0 ≤ 2^i*L by positivity)
      rw [pow_succ', mul_assoc (2:ℝ) (2^i) L]
      refine step.trans (le_trans (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left
        (cap i (below i hi)) (by positivity))) ?_)
      exact le_of_eq (by ring)
  refine ⟨2^m*L, by positivity, top, ?_⟩
  cases h : m with
  | zero =>
    rw [pow_zero,one_mul]
    linarith only [base,ha]
  | succ i =>
    have prev := below i (by omega)
    have all := total (i+1) (by omega)
    rw [pow_succ] at all ⊢
    linarith only [all,prev]

/-- If palinstrophy is at most four million times the cubed upper level,
then one of the tested octaves has critical mass above 1/100000. -/
theorem burst_octave_point (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (ha : 0 < A) (low : A/2 ≤ viscRate (2^n) u t)
    (hl : 0 < L) (small : L^2*mass Z^2 ≤ A/16)
    (pay : residenceViscosity (2^n) u t ≤ 4000000*A^3) :
    ∃ j : ℕ, 2^j*L < 12500/3*A ∧ 1/100000 < criticalBand (2^n) (2^j*L) (2*(2^j*L)) u t := by
  by_contra! cap
  have edges (m : ℕ) (h : 32*(1/100000:ℝ)*(2^m*L) < 4*A/3) :
      criticalBand (2^n) (2^m*L) (2*(2^m*L)) u t ≤ 1/100000 :=
    cap m (by linarith only [h])
  obtain ⟨R,pos,top,stock⟩ := octave_select cut data ht hl (by norm_num : (0:ℝ) < 1/100000)
    (show 0 < 4*A/3 by positivity) edges
  have quarter : A/4 + lowEnstrophy (2^n) R u t ≤ viscRate (2^n) u t := by
    linarith only [small,stock,low,ha]
  have bound : R^2*A ≤ 16000000*A^3 := by
    linarith only [pay, octave_tail (2^n) u t pos, mul_le_mul_of_nonneg_left quarter (sq_nonneg R)]
  have scale : 12500/3*A ≤ R := by linarith only [top]
  have sq := pow_le_pow_left₀ (by positivity) scale 2
  linarith only [bound,mul_le_mul_of_nonneg_right sq ha.le,pow_pos ha 3]

/-- A cap on the relevant octaves forces an instantaneous palinstrophy cost. -/
theorem burst_octave_rate (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (ha : 0 < A) (low : A/2 ≤ viscRate (2^n) u t)
    (hl : 0 < L) (hb : 0 < B) (small : L^2*mass Z^2 ≤ A/4)
    (cap : ∀ m : ℕ, 32*B*(2^m*L) < A →
      criticalBand (2^n) (2^m*L) (2*(2^m*L)) u t ≤ B) :
    A^2 * viscRate (2^n) u t ≤ 4096 * B^2 * residenceViscosity (2^n) u t := by
  obtain ⟨R,pos,top,stock⟩ := octave_select cut data ht hl hb ha cap
  have split : 4 * lowEnstrophy (2^n) R u t ≤ 3 * viscRate (2^n) u t := by
    linarith only [stock,small,low]
  have pay : R^2 * viscRate (2^n) u t ≤ 4 * residenceViscosity (2^n) u t := by
    linarith only [octave_tail (2^n) u t pos,mul_le_mul_of_nonneg_left split (sq_nonneg R)]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le top 2)
    (visc_rate_nonneg (2^n) u t),mul_le_mul_of_nonneg_left pay (sq_nonneg B)]

/-- It suffices to check only those dyadic lower edges strictly below A/(32B). -/
theorem burst_dyadic_loss (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 < A)
    (range : ∀ r ∈ Icc s t, A/2 ≤ viscRate (2^n) u r ∧ viscRate (2^n) u r ≤ A)
    (hl : 0 < L) (hb : 0 < B) (small : L^2*mass Z^2 ≤ A/4)
    (cap : ∀ r ∈ Icc s t, ∀ m : ℕ, 32*B*(2^m*L) < A →
      criticalBand (2^n) (2^m*L) (2*(2^m*L)) u r ≤ B) :
    A^2 * (viscLoss (2^n) u t - viscLoss (2^n) u s) ≤
      4096 * B^2 * (farDrain (2^n) u t - farDrain (2^n) u s) := by
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have d := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have p := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  rw [visc_loss_eq cut hs st ht, burst_drain_eq cut hs st ht,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (4096 * B^2)]
  refine intervalIntegral.integral_mono_on st (d.const_mul _) (p.const_mul _) ?_
  intro r hr
  exact burst_octave_rate cut data (sub hr) ha (range r hr).1 hl hb small (cap r hr)

theorem burst_octave_loss (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 < A)
    (range : ∀ r ∈ Icc s t, A/2 ≤ viscRate (2^n) u r ∧ viscRate (2^n) u r ≤ A)
    (hl : 0 < L) (hb : 0 < B) (small : L^2*mass Z^2 ≤ A/4)
    (cap : ∀ r ∈ Icc s t, ∀ R : ℝ, L ≤ R → criticalBand (2^n) R (2*R) u r ≤ B) :
    A^2 * (viscLoss (2^n) u t - viscLoss (2^n) u s) ≤
      4096 * B^2 * (farDrain (2^n) u t - farDrain (2^n) u s) := by
  refine burst_dyadic_loss cut data hs st ht ha range hl hb small ?_
  intro r hr m _
  exact cap r hr _ (le_mul_of_one_le_left hl.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))

end PeriodicFlow
