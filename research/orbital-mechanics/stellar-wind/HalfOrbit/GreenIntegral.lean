import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import HalfOrbit.GreenArc

/-!
# Comparing the two signed contributions

The positive arc contributes at least two thirds of the change in
slope. The remaining interval contributes at worst a quadratic cost
in its length times the absolute slope at the crossing.
-/

noncomputable section
namespace HalfOrbit.Green
open Real Set intervalIntegral

variable {H P A C : ℝ → ℝ} {a b c : ℝ}

lemma Arc.gain (h : Arc H P A a b) (hab : a ≤ b) (ha : H a = 0) (hb : H b = 0)
    (pos : ∀ t ∈ Ioo a b, 0 < H t)
    (hA : ContinuousOn A (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hi : ∀ t ∈ Icc a b, A t ≤ 3 * C t / 2) :
    2/3 * (P a - P b) ≤ ∫ t in a..b, C t * H t := by
  have hh (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ H t := by
    rcases ht.1.eq_or_lt with rfl|hs
    · exact ha.ge
    rcases ht.2.eq_or_lt with rfl|hu
    · exact hb.ge
    exact (pos t ⟨hs,hu⟩).le
  have hp := integral_eq_sub_of_hasDerivAt_of_le hab h.cP h.dP
    ((hA.mul h.cH).neg.intervalIntegrable_of_Icc hab)
  have he := integral_mono_on (f := fun t => (-2/3) * (-(A t * H t)))
    (g := fun t => C t * H t) (μ := MeasureTheory.volume) hab
    ((continuousOn_const.mul (hA.mul h.cH).neg).intervalIntegrable_of_Icc hab)
    ((hC.mul h.cH).intervalIntegrable_of_Icc hab)
    (fun t ht => by linarith [mul_le_mul_of_nonneg_right (hi t ht) (hh t ht)])
  rw [integral_const_mul, hp] at he
  linarith

private lemma Arc.linear_bound (h : Arc H P A a b) (ha : H a = 0) (hp : 0 < P a)
    (hlen : b-a ≤ 1) (t : ℝ) (ht : t ∈ Icc a b) :
    0 ≤ H t ∧ H t ≤ (81/80) * (t-a) * P a := by
  rcases ht.1.eq_or_lt with rfl|hat
  · simp [ha]
  have ok := h.short ha hp hlen
  refine ⟨(ok _ ⟨hat,ht.2⟩).le,?_⟩
  have hta : t-a ≤ 1 := by linarith [ht.2]
  have upper_le : upper (t-a) ≤ (81/80) * (t-a) := by
    have hs : (t-a)^2 ≤ 1 := by nlinarith
    unfold upper
    linarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hat.le)]
  exact ((h.restrict le_rfl ht.2).upper_bound hat (by linarith [pi_gt_three]) ha
    (fun s hs => ok s ⟨hs.1,hs.2.le.trans ht.2⟩)).trans
    (mul_le_mul_of_nonneg_right upper_le hp.le)

lemma Arc.cost (h : Arc H P A a b) (hab : a ≤ b) (ha : H a = 0) (hp : P a < 0)
    (hlen : b-a ≤ 1) (hC : ContinuousOn C (Icc a b)) (cle : ∀ t ∈ Icc a b, C t ≤ 2) :
    (81/80) * (b-a)^2 * P a ≤ ∫ t in a..b, C t * H t := by
  let F := fun t => (81/80) * (t-a)^2 * P a
  let f := fun t => 2 * (81/80) * (t-a) * P a
  have dF (t : ℝ) : HasDerivAt F (f t) t := by
    convert (((((hasDerivAt_id' t).sub_const a).pow 2).const_mul (81/80)).mul_const
      (P a)) using 1
    unfold f
    ring
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun t => (dF t).continuousAt
  have cf : Continuous f :=
    (continuous_const.mul (continuous_id.sub continuous_const)).mul continuous_const
  have hle (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ C t * H t := by
    obtain ⟨h₁,h₂⟩ := h.neg.linear_bound (by simp [ha]) (neg_pos.mpr hp) hlen t ht
    dsimp [f]
    linarith [mul_le_mul_of_nonneg_right (cle t ht) h₁]
  have he := integral_mono_on (μ := MeasureTheory.volume) hab
    (cf.continuousOn.intervalIntegrable_of_Icc hab) ((hC.mul h.cH).intervalIntegrable_of_Icc hab) hle
  rw [integral_eq_sub_of_hasDerivAt_of_le hab cF.continuousOn (fun t _ => dF t)
    (cf.continuousOn.intervalIntegrable_of_Icc hab)] at he
  simpa [F] using he

/-- Above length 2.34 the final slope alone pays for the tail. For shorter
positive arcs both endpoint slopes contribute to the strict inequality. -/
lemma Arc.balance (h : Arc H P A a c) (ha : H a = 0) (hp : 0 < P a)
    (hc : H c = 0) (hn : P c < 0) (pos : ∀ t ∈ Ioo a c, 0 < H t)
    (space : (11:ℝ)/5 < c-a) (hcb : c ≤ b) (hlen : b-a ≤ π) :
    0 < 2/3 * (P a - P c) + 81/80 * (b-c)^2 * P c := by
  rcases le_total (117/50) (c-a) with big|small
  · have hs : (b-c)^2 ≤ (81/100)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hcb) (by linarith [pi_lt_d4]) _
    linarith [mul_le_mul_of_nonpos_right hs hn.le]
  · have hs : (b-c)^2 ≤ (33/35)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hcb) (by linarith [pi_lt_d4]) _
    linarith [mul_le_mul_of_nonpos_right hs hn.le, h.slope_ratio ha hp hc pos space small]

end HalfOrbit.Green
