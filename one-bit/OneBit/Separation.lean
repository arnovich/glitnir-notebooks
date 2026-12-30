import OneBit.Decay
import OneBit.Exp
import OneBit.Plan

/-! # The distance between two possible readings

Start both histories at full production. Their first three coordinates
agree, so the gap D between the two metabolite levels grows by the
extra removal in the loaded history, less a term proportional to D.
After time 2 the extra demand is certain in the loaded history.
-/

namespace OneBit
open MissingBit Set
noncomputable section

/-- Comparison from the common initial state gives D ≥ 0 even before
the possible switch. Once demand has arrived we can bound the gap rate
using just the unloaded trajectory and the gap. -/
private theorem gap_balance {p : Plant} {x₀ : State} {α τ : ℝ} {x y : ℝ → State}
    (hi : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (ht : τ ∈ Icc 1 2)
    (hx : Run p (load α τ false) (fixed (pulse 0)) x₀ x)
    (hy : Run p (load α τ true) (fixed (pulse 0)) x₀ y) :
    ∃ r, Balance (fun t => x t 3 - y t 3) r ∧ 0 ≤ x 2 3 - y 2 3 ∧
      ∀ t ∈ Icc (2 : ℝ) 25, 0.86 * x t 3 - 1.916 * (x t 3 - y t 3) ≤ r t := by
  have hv := pulse_schedule 0
  have hd := demand_load ha τ false
  have he := demand_load ha τ true
  have py := hy.bounds he hv.policy hi
  have eq := common_upstream p hd hv.policy hx.toIntegralSolution hy.toIntegralSolution
    (hx.bounds hd hv.policy hi) py
  let r (t : ℝ) := rhs p (load α τ false) (fixed (pulse 0)) t (x t) 3 -
    rhs p (load α τ true) (fixed (pulse 0)) t (y t) 3
  have balance : Balance (fun t => x t 3 - y t 3) r := by
    simpa [r, sub_eq_add_neg] using
      (hx.toIntegralSolution.coord 3).add ((hy.toIntegralSolution.coord 3).mul (-1))
  have rate (t : ℝ) (h : t ∈ horizon) :
      r t = removal p (load α τ true t) (y t 3) -
        (p.b + growth p (y t)) * (x t 3 - y t 3) := by
    obtain ⟨hs, _, hE⟩ := eq t h
    simpa [r, rhs, fixed, load] using
      gap_identity p (load α τ true t) (pulse 0 t) (x t) (y t) hs hE
  have nonneg : ∀ t ∈ horizon, 0 ≤ x t 3 - y t 3 := by
    apply balance.nonneg
    · intro t h neg
      rw [rate t h]
      have hcoef : 0 ≤ p.b + growth p (y t) := by
        linarith [p.hb.1, (growth_bounds p (py t h)).1]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hcoef neg.le).trans
        (removal_bounds p (he.2 t h) (py t h 3).1).1)
    · rw [hx.toIntegralSolution.start, hy.toIntegralSolution.start, sub_self]
  refine ⟨r, balance, nonneg 2 (by norm_num [horizon]), ?_⟩
  intro t h
  have h' : t ∈ horizon := ⟨by linarith [h.1], h.2⟩
  have hτ : τ ≤ t := ht.2.trans h.1
  rw [rate t h', show load α τ true t = α by simp [load, hτ]]
  have loss := stepped_loss p ha ⟨(py t h' 3).1, m_cap hi he hv hy t h'⟩
  have tilt := mul_le_mul_of_nonneg_right (add_le_add p.hb.2 (growth_cap hi he hv hy h'))
    (nonneg t h')
  linarith

/-- The transient term in the unloaded lower bound. -/
private def transient (t : ℝ) : ℝ := Real.exp (-1.056 * t)

private theorem transient_balance :
    Balance transient (fun t => -1.056 * transient t) := by
  have hc : Continuous transient := by unfold transient; fun_prop
  have hv : Continuous (fun t => -1.056 * transient t) := by fun_prop
  refine ⟨hc.continuousOn, hv.intervalIntegrable _ _, ?_⟩
  intro a _ b _
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hv.intervalIntegrable a b)
  intro t _
  unfold transient
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-1.056)).exp

/-- Write the unloaded lower bound as a constant minus gapTransient times the transient. -/
def gapTransient : ℝ := 0.14 * 14.4 / 1.056 - 0.737

/-- Equilibrium of the lower comparison for D plus the transient correction. -/
def gapEquilibrium : ℝ := 0.86 * (0.14 * 14.4 / 1.056 - 0.14 * (20 / 11)) / 1.916

/-- A rational lower bound on the gap after the latest possible step. -/
def gapMin (T : ℝ) : ℝ :=
  gapEquilibrium + (gapTransient * lo 2.112 - gapEquilibrium) * hi (1.916 * (T - 2)) - gapTransient * hi (1.056 * T)

private theorem numerical_gap {T : ℝ} (ht : T ∈ Icc 2 4) :
    gapMin T ≤ gapEquilibrium + (gapTransient * transient 2 - gapEquilibrium) * Real.exp (-1.916 * (T - 2)) - gapTransient * transient T := by
  have first : lo 2.112 ≤ transient 2 := by
    rw [transient, show -1.056 * (2 : ℝ) = -2.112 by norm_num]
    exact lo_le (by norm_num)
  have tail : Real.exp (-1.916 * (T - 2)) ≤ hi (1.916 * (T - 2)) := by
    rw [neg_mul]
    exact le_hi (by constructor <;> linarith [ht.1, ht.2])
  have last : transient T ≤ hi (1.056 * T) := by
    rw [transient, neg_mul]
    exact le_hi (by constructor <;> linarith [ht.1, ht.2])
  have hB : 0 ≤ gapTransient := by norm_num [gapTransient]
  have negative : gapTransient * lo 2.112 - gapEquilibrium ≤ 0 := by norm_num [gapTransient, gapEquilibrium, lo]
  unfold gapMin
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left last hB)
  apply add_le_add_right
  exact (mul_le_mul_of_nonpos_left tail negative).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left first hB) le_rfl)
      (Real.exp_nonneg _))

/-- The gap is bounded by cancelling the transient in the no-demand
lower estimate. The two decay rates differ by exactly 0.86. -/
theorem calibrated_gap {p : Plant} {x₀ : State} {α τ T : ℝ} {x y : ℝ → State}
    (hi : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (ht : τ ∈ Icc 1 2)
    (hx : Run p (load α τ false) (fixed (pulse 0)) x₀ x)
    (hy : Run p (load α τ true) (fixed (pulse 0)) x₀ y) (time : T ∈ Icc 2 4)
    (floor : ∀ t ∈ Icc (2 : ℝ) T, 0.14 * 14.4 / 1.056 +
      (0.737 - 0.14 * 14.4 / 1.056) * Real.exp (-1.056 * t) -
        0.14 * (20 / 11) ≤ x t 3) : gapMin T ≤ x T 3 - y T 3 := by
  obtain ⟨r, gap, initial, slope⟩ := gap_balance hi ha ht hx hy
  have h2 : (2 : ℝ) ∈ horizon := by norm_num [horizon]
  have hT : T ∈ horizon := ⟨by linarith [time.1], by linarith [time.2]⟩
  have corrected := gap.add (transient_balance.mul gapTransient)
  have lower := decay_lower corrected h2 hT time.1 (k := 1.916) (c := gapEquilibrium)
    (by norm_num) (by
      intro t h
      have hg := slope t ⟨h.1.le, h.2.le.trans hT.2⟩
      have hf := floor t (Ioo_subset_Icc_self h)
      unfold gapTransient gapEquilibrium transient
      linarith only [hf, hg])
  have start := mul_nonneg initial (Real.exp_pos (-1.916 * (T - 2))).le
  linarith only [numerical_gap time, lower, start]

end
end OneBit
