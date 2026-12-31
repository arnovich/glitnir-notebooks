import SAIF.Pool

/-! # How the sensor limits the supply

When the free output rises far enough above a multiple of the sensor
variable, the sensor must rise faster than the output can escape.
With zero load, the first controller pool obeys a sharper bound on that
part of the state space.
-/

namespace SAIF
open Set

/-- In both load phases the net binding rate is nonnegative above α. -/
theorem output_phase {L a b : ℝ} {X : ℝ → State} (hL : L = 0 ∨ L = 2)
    (hs : solves L a b X) (hp : ∀ t ∈ Icc a b, physical L (X t))
    (hb : ∀ t ∈ Icc a b, bounded (X t)) (hi : X a 1 ≤ alpha) :
    ∀ t ∈ Icc a b, X t 1 ≤ alpha := by
  apply ceiling (f := fun t => X t 1) (d := fun t => field L (X t) 1) hi
  · exact fun t ht => hasDerivWithinAt_pi.mp (hs t ht) 1
  intro t ht high
  have x : X t 0 ≤ alpha := (hp t ht 0).2
  have c : X t 4 ≤ L := (hp t ht 4).2
  have nonneg : 0 ≤ flux L (X t) := by
    unfold flux
    rcases hL with h | h
    · linarith [mul_nonneg (hp t ht 1).1 (sub_nonneg.mpr c)]
    · have y : 3 ≤ X t 1 := (show (3 : ℝ) ≤ alpha by norm_num [alpha]).trans high.le
      linarith [mul_le_mul_of_nonneg_right y (sub_nonneg.mpr c), (hb t ht).2.1]
  change X t 0 - X t 1 - flux L (X t) ≤ 0
  linarith

private theorem lag_rate {L k : ℝ} {p : State} (hp : physical L p)
    (hk : 0 ≤ k) (supply : p 0 + p 4 ≤ k * (2 / 25))
    (loss : 8 * p 2 + 3 / 100 ≤ k) (large : 2 / 25 < p 1 - k * p 3) :
    field L p 1 - k * field L p 3 ≤ 0 := by
  have cap : p 4 ≤ L := (hp 4).2
  have y : field L p 1 ≤ p 0 + p 4 := by
    change p 0 - p 1 - (p 1 * (L - p 4) - p 4) ≤ p 0 + p 4
    linarith [(hp 1).1, mul_nonneg (hp 1).1 (sub_nonneg.mpr cap)]
  have z : 2 / 25 ≤ field L p 3 := by
    change 2 / 25 ≤ p 1 - 8 * p 2 * p 3 - 3 / 100 * p 3
    linarith [mul_le_mul_of_nonneg_right loss (hp 3).1]
  exact sub_nonpos.mpr (y.trans (supply.trans (mul_le_mul_of_nonneg_left z hk)))

/-- Before the switch, the weighted bound gives a sensor loss coefficient below 56
whenever the lag would exceed the stated threshold. -/
theorem lag_pre {a b : ℝ} {X : ℝ → State} (hs : solves 0 a b X)
    (hp : ∀ t ∈ Icc a b, physical 0 (X t)) (hpool : ∀ t ∈ Icc a b, pool (X t))
    (start : X a = 0) : ∀ t ∈ Icc a b, X t 1 - 56 * X t 3 ≤ 2 / 25 := by
  apply ceiling (f := fun t => X t 1 - 56 * X t 3)
    (d := fun t => field 0 (X t) 1 - 56 * field 0 (X t) 3)
  · norm_num [start]
  · intro t ht
    have d := hasDerivWithinAt_pi.mp (hs t ht)
    exact (d 1).sub ((d 3).const_mul 56)
  intro t ht high
  have x : X t 0 ≤ alpha := (hp t ht 0).2
  have y : X t 1 ≤ alpha + 0 := (hp t ht 1).2
  have c : X t 4 ≤ 0 := (hp t ht 4).2
  have w := (hpool t ht).1
  unfold weighted at w
  have amax : alpha ≤ 317 / 100 := by norm_num [alpha]
  exact lag_rate (hp t ht) (by norm_num) (by linarith) (by linarith) high

/-- With the load present, the sum of the controller variables bounds the loss. -/
theorem lag_post {a b : ℝ} {X : ℝ → State} (hs : solves 2 a b X)
    (hp : ∀ t ∈ Icc a b, physical 2 (X t)) (hpool : ∀ t ∈ Icc a b, pool (X t))
    (start : X a 1 - 65 * X a 3 ≤ 2 / 25) :
    ∀ t ∈ Icc a b, X t 1 - 65 * X t 3 ≤ 2 / 25 := by
  apply ceiling (f := fun t => X t 1 - 65 * X t 3)
    (d := fun t => field 2 (X t) 1 - 65 * field 2 (X t) 3) start
  · intro t ht
    have d := hasDerivWithinAt_pi.mp (hs t ht)
    exact (d 1).sub ((d 3).const_mul 65)
  intro t ht high
  have x : X t 0 ≤ alpha := (hp t ht 0).2
  have c : X t 4 ≤ 2 := (hp t ht 4).2
  have amax : alpha ≤ 317 / 100 := by norm_num [alpha]
  exact lag_rate (hp t ht) (by norm_num) (by linarith)
    (by linarith [(hpool t ht).2, (hp t ht 3).1]) high

end SAIF
