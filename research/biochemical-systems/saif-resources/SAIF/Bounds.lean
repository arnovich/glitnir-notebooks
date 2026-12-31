import SAIF.Invariant

/-! # Three bounds that survive a change of binding capacity

Binding moves material between the free and occupied pools. It cancels out
of their total. A first bound on the total limits occupancy, which in turn
sharpens the total bound. Finally, the controller difference limits the
precursor supply when the combined quantity is large.
-/

namespace SAIF
open Set

/-- These inequalities refer only to the state and can cross the switch unchanged. -/
def bounded (p : State) : Prop :=
  p 1 + p 4 ≤ 22 / 5 ∧ p 4 ≤ 3 / 2 ∧ p 0 + (p 1 + p 4) + (p 3 - p 2) ≤ 39 / 5

/-- For total output q and occupancy at most C, q' ≤ α + 4C/5 − q. -/
private theorem total_bound {L a b C A : ℝ} {X : ℝ → State}
    (hs : solves L a b X) (hp : ∀ t ∈ Icc a b, physical L (X t))
    (cap : ∀ t ∈ Icc a b, X t 4 ≤ C) (limit : alpha + 4 / 5 * C ≤ A)
    (start : X a 1 + X a 4 ≤ A) : ∀ t ∈ Icc a b, X t 1 + X t 4 ≤ A := by
  apply ceiling (f := fun t => X t 1 + X t 4)
    (d := fun t => field L (X t) 1 + field L (X t) 4) start
  · intro t ht
    have d := hasDerivWithinAt_pi.mp (hs t ht)
    exact (d 1).add (d 4)
  · intro t ht excess
    change X t 0 - X t 1 - flux L (X t) + (flux L (X t) - X t 4 / 5) ≤ 0
    linarith [cap t ht, show X t 0 ≤ alpha from (hp t ht 0).2]

/-- Above 1.5 occupied sites there are fewer than 3.3 units of free output.
This limits association to 1.65 while loss exceeds 1.8. -/
private theorem occupancy_bound {L a b : ℝ} {X : ℝ → State}
    (hL : L ≤ 2) (hs : solves L a b X) (hp : ∀ t ∈ Icc a b, physical L (X t))
    (total : ∀ t ∈ Icc a b, X t 1 + X t 4 ≤ 24 / 5)
    (start : X a 4 ≤ 3 / 2) : ∀ t ∈ Icc a b, X t 4 ≤ 3 / 2 := by
  apply ceiling (f := fun t => X t 4) (d := fun t => field L (X t) 4) start
  · exact fun t ht => hasDerivWithinAt_pi.mp (hs t ht) 4
  · intro t ht excess
    have free : X t 1 ≤ 33 / 10 := by linarith [total t ht]
    have sites : L - X t 4 ≤ 1 / 2 := by linarith
    have room : 0 ≤ L - X t 4 := sub_nonneg.mpr (hp t ht 4).2
    have binding := mul_le_mul free sites room (by norm_num)
    change X t 1 * (L - X t 4) - X t 4 - X t 4 / 5 ≤ 0
    linarith

/-- Above the last ceiling the second controller variable exceeds 1/5,
which forces the supply below the reference input. -/
private theorem combined_bound {L a b : ℝ} {X : ℝ → State}
    (hs : solves L a b X) (hp : ∀ t ∈ Icc a b, physical L (X t))
    (total : ∀ t ∈ Icc a b, X t 1 + X t 4 ≤ 22 / 5)
    (start : X a 0 + (X a 1 + X a 4) + (X a 3 - X a 2) ≤ 39 / 5) :
    ∀ t ∈ Icc a b, X t 0 + (X t 1 + X t 4) + (X t 3 - X t 2) ≤ 39 / 5 := by
  apply ceiling (f := fun t => X t 0 + (X t 1 + X t 4) + (X t 3 - X t 2))
    (d := fun t => field L (X t) 0 + (field L (X t) 1 + field L (X t) 4) +
      (field L (X t) 3 - field L (X t) 2)) start
  · intro t ht
    have d := hasDerivWithinAt_pi.mp (hs t ht)
    exact ((d 0).add ((d 1).add (d 4))).add ((d 3).sub (d 2))
  · intro t ht excess
    have precursor : X t 0 ≤ 16 / 5 :=
      le_trans (show X t 0 ≤ alpha from (hp t ht 0).2) (by norm_num [alpha])
    have gap : 1 / 5 < X t 3 - X t 2 := by linarith [total t ht]
    have sensor : 1 / 5 < X t 3 := by linarith [(hp t ht 2).1]
    have supply : control (X t) ≤ 2 := by
      apply (div_le_iff₀ (add_pos_of_pos_of_nonneg kappa_pos (hp t ht 3).1)).mpr
      unfold alpha kappa
      linarith
    change control (X t) - X t 0 +
      (X t 0 - X t 1 - flux L (X t) + (flux L (X t) - X t 4 / 5)) +
      (X t 1 - 8 * X t 2 * X t 3 - 3 / 100 * X t 3 -
        (2 - 8 * X t 2 * X t 3 - 3 / 100 * X t 2)) ≤ 0
    linarith [(hp t ht 4).1]

/-- Each phase preserves the same three bounds for every capacity up to two. -/
theorem bounds_phase {L a b : ℝ} {X : ℝ → State} (hL : L ≤ 2)
    (hs : solves L a b X) (hp : ∀ t ∈ Icc a b, physical L (X t))
    (hi : bounded (X a)) : ∀ t ∈ Icc a b, bounded (X t) := by
  have cap : ∀ t ∈ Icc a b, X t 4 ≤ 2 :=
    fun t ht => le_trans (show X t 4 ≤ L from (hp t ht 4).2) hL
  have coarse := total_bound (A := 24 / 5) hs hp cap (by norm_num [alpha])
    (by linarith [hi.1])
  have occupied := occupancy_bound hL hs hp coarse hi.2.1
  have total := total_bound hs hp occupied (by norm_num [alpha]) hi.1
  have combined := combined_bound hs hp total hi.2.2
  exact fun t ht => ⟨total t ht, occupied t ht, combined t ht⟩

end SAIF
