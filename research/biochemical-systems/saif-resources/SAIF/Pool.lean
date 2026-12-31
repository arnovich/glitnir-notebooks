import SAIF.Bounds
import SAIF.Feedback

/-! # Bounding the sum of the controller variables

We first bound a weighted difference, using the rational precursor supply.
Together with the total-output estimate this places the unweighted difference
inside a symmetric interval. When the sum exceeds eight, the common quadratic
loss must then outweigh both inputs.
-/

namespace SAIF
open Set

/-- A weighted difference that includes all three material pools. -/
noncomputable def weighted (p : State) : ℝ :=
  p 2 - 33 / 50 * p 3 - 4 / 5 * (p 0 + (p 1 + p 4))

private theorem weighted_rate {L : ℝ} {p : State} (hp : physical L p)
    (hb : bounded p) (large : 91 / 50 < weighted p) : weighted (field L p) ≤ 0 := by
  have q0 := add_nonneg (hp 1).1 (hp 4).1
  have paid := feedback_payment (hp 3).1 q0 hb.1
  have low : 91 / 50 + 4 / 5 * (p 1 + p 4) ≤ p 2 := by
    unfold weighted at large
    linarith [(hp 0).1, (hp 3).1]
  have loss := mul_le_mul_of_nonneg_right low (hp 3).1
  unfold weighted at large ⊢
  simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith only [paid, loss, large, (hp 0).1, hb.2.1]

private theorem difference_bounds {L : ℝ} {p : State} (hp : physical L p)
    (hb : bounded p) (hw : weighted p ≤ 91 / 50) :
    -(197 / 25) ≤ p 2 - p 3 ∧ p 2 - p 3 ≤ 197 / 25 := by
  have x : p 0 ≤ 317 / 100 :=
    (show p 0 ≤ alpha from (hp 0).2).trans (by norm_num [alpha])
  unfold weighted at hw
  constructor
  · linarith [hb.2.2, (hp 0).1, (hp 1).1, (hp 4).1]
  · linarith [hb.1, (hp 3).1]

private theorem sum_rate {L : ℝ} {p : State} (hp : physical L p)
    (hb : bounded p) (hw : weighted p ≤ 91 / 50) (large : 8 < p 2 + p 3) :
    field L p 2 + field L p 3 ≤ 0 := by
  obtain ⟨lo, hi⟩ := difference_bounds hp hb hw
  have cap := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)
  have excess := mul_nonneg (sub_nonneg.mpr large.le)
    (show 0 ≤ p 2 + p 3 + 8 by linarith)
  change 2 - 8 * p 2 * p 3 - 3 / 100 * p 2 +
    (p 1 - 8 * p 2 * p 3 - 3 / 100 * p 3) ≤ 0
  linarith only [cap, excess, large, hb.1, (hp 4).1]

/-- The two inequalities needed at the start of the next phase. -/
def pool (p : State) : Prop := weighted p ≤ 91 / 50 ∧ p 2 + p 3 ≤ 8

/-- The controller cap needs neither a tracking bound nor a sharp output peak. -/
theorem pool_phase {L a b : ℝ} {X : ℝ → State} (hs : solves L a b X)
    (hp : ∀ t ∈ Icc a b, physical L (X t)) (hb : ∀ t ∈ Icc a b, bounded (X t))
    (hi : pool (X a)) : ∀ t ∈ Icc a b, pool (X t) := by
  have hw : ∀ t ∈ Icc a b, weighted (X t) ≤ 91 / 50 := by
    apply ceiling (f := fun t => weighted (X t)) (d := fun t => weighted (field L (X t))) hi.1
    · intro t ht
      have d := hasDerivWithinAt_pi.mp (hs t ht)
      exact ((d 2).sub ((d 3).const_mul (33 / 50))).sub
        (((d 0).add ((d 1).add (d 4))).const_mul (4 / 5))
    · exact fun t ht => weighted_rate (hp t ht) (hb t ht)
  have hsumm : ∀ t ∈ Icc a b, X t 2 + X t 3 ≤ 8 := by
    apply ceiling (f := fun t => X t 2 + X t 3)
      (d := fun t => field L (X t) 2 + field L (X t) 3) hi.2
    · intro t ht
      have d := hasDerivWithinAt_pi.mp (hs t ht)
      exact (d 2).add (d 3)
    · exact fun t ht => sum_rate (hp t ht) (hb t ht) (hw t ht)
  exact fun t ht => ⟨hw t ht, hsumm t ht⟩

end SAIF
