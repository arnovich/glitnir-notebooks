import PeriodicFlow.BurstEnvelope
import PeriodicFlow.OctaveMemory
import PeriodicFlow.OctavePair

/-! Collapse the weighted work of all measured octaves into one
potential on Fourier modes. Earlier exchanges are discounted at
their respective viscous rates. The pair orientation can vary in time. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def octaveField (N : ℝ) (u : ℝ → Spectrum) (L H d x : ℝ) :=
  octavePotential (octaveGrid L H) (fun j => 2^j*L)
    (fun j => Real.exp (4*(2^j*L)^2*d) * octaveActive N u (2^j*L) x / (2^j*L)^2)

def octaveExchangeRate (N : ℝ) (u : ℝ → Spectrum) (L H d x : ℝ) :=
  let w := octaveField N u L H d x
  ∑ k ∈ (log_finite N).toFinset,
    ∑ q ∈ (log_finite N).toFinset with w q < w k,
      (w k - w q) * triExchange (velocity frequency (u x)) k q

def octaveExchange (N : ℝ) (u : ℝ → Spectrum) (L H v s t : ℝ) :=
  (∫ x in v..s, octaveExchangeRate N u L H (x-s) x) +
  (∫ x in s..t, octaveExchangeRate N u L H 0 x)

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T v s t : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
include cut data

private theorem exchange_interval (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (L H : ℝ) {d : ℝ → ℝ} (hd : Continuous d) :
    (∫ x in s..t, octaveExchangeRate (2^n) u L H (d x) x) =
    ∑ j ∈ octaveGrid L H, (∫ x in s..t, Real.exp (4*(2^j*L)^2*d x) *
      (octaveActive (2^n) u (2^j*L) x * octaveFlow (2^n) u (2^j*L) x)) / (2^j*L)^2 := by
  let R (j : ℕ) := 2^j*L
  let a (j : ℕ) (x : ℝ) := Real.exp (4*R j^2*d x) * octaveActive (2^n) u (R j) x / R j^2
  let g (j : ℕ) (x : ℝ) := a j x * octaveFlow (2^n) u (R j) x
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have integrable (j : ℕ) (_ : j ∈ octaveGrid L H) :
      IntervalIntegrable (g j) volume s t := by
    have e : Continuous (fun x => Real.exp (4*R j^2*d x)) := (continuous_const.mul hd).rexp
    have c := ((e.continuousOn.mul (octave_active_cont cut (R j))).div_const (R j^2)).mul
      (octave_flow_cont cut (R j))
    exact (c.mono sub).intervalIntegrable_of_Icc st
  calc
    _ = ∫ x in s..t, ∑ j ∈ octaveGrid L H, g j x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le st] at hx
      exact (octave_pair_sum cut data (sub hx) (octaveGrid L H) R (fun j => a j x)).symm
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum integrable]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro x _
      unfold g a R
      ring

theorem octave_exchange (hv : 0 ≤ v) (vs : v ≤ s) (st : s ≤ t) (ht : t ≤ T) (L H : ℝ) :
    (∑ j ∈ octaveGrid L H, octaveMemory (2^n) u (2^j*L) v s t) =
      octaveExchange (2^n) u L H v s t := by
  rw [octaveExchange,exchange_interval cut data hv vs (st.trans ht) L H
    (d := fun x => x-s) (by fun_prop),exchange_interval cut data (hv.trans vs) st ht L H
    (d := fun _ => 0) continuous_const]
  simp only [octaveMemory,octaveWork,add_div,Finset.sum_add_distrib,mul_zero,
    Real.exp_zero,one_mul]

omit cut data in
private theorem exchange_integral_nonpos {a b : ℝ} {g : ℝ → ℝ}
    (ab : a ≤ b) (h : ∀ x ∈ Icc a b, g x ≤ 0) : (∫ x in a..b, g x) ≤ 0 := by
  have hn : 0 ≤ ∫ x in a..b, -g x :=
    intervalIntegral.integral_nonneg ab fun x hx => neg_nonneg.mpr (h x hx)
  rwa [intervalIntegral.integral_neg,neg_nonneg] at hn

theorem octave_exchange_nonpos (hv : 0 ≤ v) (vs : v ≤ s) (st : s ≤ t) (ht : t ≤ T) (L H : ℝ)
    (down : ∀ x ∈ Icc v t, ∀ k ∈ (log_finite (2^n)).toFinset,
      ∀ q ∈ (log_finite (2^n)).toFinset, 0 < triExchange (velocity frequency (u x)) k q →
        octaveField (2^n) u L H (min (x-s) 0) x k ≤ octaveField (2^n) u L H (min (x-s) 0) x q) :
    octaveExchange (2^n) u L H v s t ≤ 0 := by
  have rate (x : ℝ) (hx : x ∈ Icc v t) :
      octaveExchangeRate (2^n) u L H (min (x-s) 0) x ≤ 0 := by
    let R (j : ℕ) := 2^j*L
    let a (j : ℕ) := Real.exp (4*R j^2*min (x-s) 0) * octaveActive (2^n) u (R j) x / R j^2
    have mem : x ∈ Icc (0:ℝ) T := ⟨hv.trans hx.1,hx.2.trans ht⟩
    exact (octave_pair_sum cut data mem (octaveGrid L H) R a).symm.trans_le
      (octave_pair_nonpos cut data mem (octaveGrid L H) R a (down x hx))
  refine add_nonpos (exchange_integral_nonpos vs ?_) (exchange_integral_nonpos st ?_)
  · intro x hx
    simpa only [min_eq_left (sub_nonpos.mpr hx.2)] using rate x ⟨hx.1,hx.2.trans st⟩
  · intro x hx
    simpa only [min_eq_right (sub_nonneg.mpr hx.1)] using rate x ⟨vs.trans hx.1,hx.2⟩

end PeriodicFlow
