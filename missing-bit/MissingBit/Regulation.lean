import MissingBit.Comparison

/-! # A feedback rule that keeps the metabolite in range

The enzyme cannot change instantaneously. Add a fraction of its current
amount to the metabolite level to form R = M + 0.19 E. At low R the
controller produces at its maximum rate. At high R it produces at its
minimum rate. Comparing R with three straight lines gives a deadline
that works for every admissible demand history.
-/

namespace MissingBit
noncomputable section
open Set

/-- Below the transition interval the feedback gives maximum production. -/
private theorem regulator_high {m : ℝ} (t : ℝ) (hm : m ≤ 24 / 25) :
    regulator t m = 72 / 5 := by
  unfold regulator
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- Above the transition interval the feedback gives minimum production. -/
private theorem regulator_low {m : ℝ} (t : ℝ) (hm : 26 / 25 ≤ m) :
    regulator t m = 41 / 5 := by
  unfold regulator
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- The two production limits force inward motion at the enzyme thresholds. -/
private theorem enzyme_rates (p : Plant) (t d : ℝ) {z : State} (hz : Physical z) :
    (z 2 < 49 / 50 → 0 ≤ field p d (regulator t (z 3)) z 2) ∧
    (20 / 11 < z 2 → field p d (regulator t (z 3)) z 2 ≤ 0) := by
  have hg := growth_bounds p hz
  have he := (hz 2).1
  have hu : regulator t (z 3) ∈ Icc (41 / 5) (72 / 5) :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  change (z 2 < 49 / 50 → 0 ≤ regulator t (z 3) - (p.decay + growth p z) * z 2) ∧
    (20 / 11 < z 2 → regulator t (z 3) - (p.decay + growth p z) * z 2 ≤ 0)
  constructor
  · intro h
    linarith [hu.1, mul_le_mul_of_nonneg_right (add_le_add p.hdecay.2 hg.2) he]
  · intro h
    linarith [hu.2, mul_le_mul_of_nonneg_right (add_le_add p.hdecay.1 hg.1) he]

/-- At low R the guaranteed rise is faster when R is further from the band. -/
private theorem rising (p : Plant) (t : ℝ) {d : ℝ} (hd : d ∈ Icc 0 (101 / 100))
    {z : State} (hz : Physical z) (he : z 2 ∈ Icc (49 / 50) (20 / 11))
    (hl : z 3 + 19 / 100 * z 2 < 63 / 55) :
    61 / 25 - 259 / 125 * (z 3 + 19 / 100 * z 2) ≤
      field p d (regulator t (z 3)) z 3 + 19 / 100 * field p d (regulator t (z 3)) z 2 := by
  have hm := (hz 3).1
  have he0 := (hz 2).1
  have hg := (growth_bounds p hz).2
  have hr := (removal_bounds p hd hm).2
  rw [regulator_high t (by linarith [he.1] : z 3 ≤ 24 / 25)]
  change _ ≤ p.a * z 2 - (p.b + growth p z) * z 3 - removal p d (z 3) +
    19 / 100 * (72 / 5 - (p.decay + growth p z) * z 2)
  linarith [he.2, mul_le_mul_of_nonneg_right p.ha.1 he0,
    mul_le_mul_of_nonneg_right (add_le_add p.hb.2 hg) hm,
    mul_le_mul_of_nonneg_right (add_le_add p.hdecay.2 hg) he0]

/-- At high R even zero removal leaves a strict negative rate. -/
private theorem falling (p : Plant) (t : ℝ) {d : ℝ} (hd : d ∈ Icc 0 (101 / 100))
    {z : State} (hz : Physical z) (he : z 2 ∈ Icc (49 / 50) (20 / 11))
    (hu : 6931 / 5000 < z 3 + 19 / 100 * z 2) :
    field p d (regulator t (z 3)) z 3 + 19 / 100 * field p d (regulator t (z 3)) z 2
      ≤ -(7 / 100) := by
  have hm := (hz 3).1
  have he0 := (hz 2).1
  have hg := (growth_bounds p hz).1
  have hr := (removal_bounds p hd hm).1
  rw [regulator_low t (by linarith [he.2] : 26 / 25 ≤ z 3)]
  change p.a * z 2 - (p.b + growth p z) * z 3 - removal p d (z 3) +
    19 / 100 * (41 / 5 - (p.decay + growth p z) * z 2) ≤ _
  linarith [he.1, mul_le_mul_of_nonneg_right p.ha.2 he0,
    mul_le_mul_of_nonneg_right (add_le_add p.hb.1 hg) hm,
    mul_le_mul_of_nonneg_right (add_le_add p.hdecay.1 hg) he0]

/-- The enzyme starts between two bounds that persist throughout the run. -/
private theorem enzyme_band (p : Plant) {d : ℝ → ℝ} {x₀ : State} {x : ℝ → State}
    (hi : Initial x₀) (h : IntegralSolution (rhs p d regulator) x₀ x)
    (hp : ∀ t ∈ horizon, Physical (x t)) :
    ∀ t ∈ horizon, x t 2 ∈ Icc (49 / 50) (20 / 11) := by
  have hi' : x 0 2 ∈ Icc (49 / 50) (20 / 11) := by
    rw [h.start]
    exact ⟨hi.e.1, by linarith [hi.e.2]⟩
  have he := h.coord 2
  intro t ht
  constructor
  · have hl := he.lower (δ := 0)
      (fun s hs => (enzyme_rates p s (d s) (hp s hs)).1)
      le_rfl hi'.1 start_mem t ht
    simpa using hl
  · exact he.le_const (fun s hs => (enzyme_rates p s (d s) (hp s hs)).2) hi'.2 t ht

/-- The two thresholds are 0.8 + 0.19 (20/11) and 1.2 + 0.19 (49/50).
The lower bound reaches 1.02 by time one, then rises more slowly. -/
private theorem weighted_band {R r : ℝ → ℝ} (h : Balance R r)
    (initial : R 0 ∈ Icc (39 / 50) (319 / 200))
    (rise : ∀ t ∈ horizon, R t < 63 / 55 → 61 / 25 - 259 / 125 * R t ≤ r t)
    (fall : ∀ t ∈ horizon, 6931 / 5000 < R t → r t ≤ -(7 / 100)) :
    ∀ t ∈ Icc (3 : ℝ) 25, R t ∈ Icc (63 / 55) (6931 / 5000) := by
  have h1 : (1 : ℝ) ∈ horizon := by norm_num [horizon]
  have fast : ∀ t ∈ horizon, R t < 51 / 50 → 1 / 4 ≤ r t := by
    intro t ht hR
    linarith [rise t ht (by linarith)]
  have step : 51 / 50 ≤ R 1 := by
    apply le_trans _ (h.lower fast (by norm_num) initial.1 start_mem 1 h1)
    norm_num
  have slow : ∀ t ∈ horizon, R t < 63 / 55 → 13 / 200 ≤ r t := by
    intro t ht hR
    linarith [rise t ht hR]
  intro t ht
  have ht1 : t ∈ Icc (1 : ℝ) 25 := ⟨by linarith [ht.1], ht.2⟩
  have ht0 : t ∈ horizon := ⟨by linarith [ht.1], ht.2⟩
  constructor
  · apply le_trans _ (h.lower slow (by norm_num) step h1 t ht1)
    exact le_min le_rfl (by linarith [ht.1])
  · apply le_trans (h.upper fall (by norm_num) initial.2 start_mem t ht0)
    exact max_le le_rfl (by linarith [ht.1])

/-- Feedback keeps M in the closed interval [0.8, 1.2] from time 3 through time 25
for every admissible demand, including histories with jumps. -/
theorem regulates (p : Plant) {d : ℝ → ℝ} {x₀ : State} {x : ℝ → State}
    (hd : Demand d) (hi : Initial x₀) (h : IntegralSolution (rhs p d regulator) x₀ x)
    (hp : ∀ t ∈ horizon, Physical (x t)) : Band x 3 25 := by
  have he := enzyme_band p hi h hp
  have hR := (h.coord 3).add ((h.coord 2).mul (19 / 100))
  have initial : x 0 3 + 19 / 100 * x 0 2 ∈ Icc (39 / 50) (319 / 200) := by
    rw [h.start]
    exact ⟨by linarith [hi.e.1, hi.m.1], by linarith [hi.e.2, hi.m.2]⟩
  have bounds := weighted_band hR initial
    (fun t ht => rising p t (hd.2 t ht) (hp t ht) (he t ht))
    (fun t ht => falling p t (hd.2 t ht) (hp t ht) (he t ht))
  intro t ht
  have e := he t ⟨by linarith [ht.1], ht.2⟩
  have R : x t 3 + 19 / 100 * x t 2 ∈ Icc (63 / 55) (6931 / 5000) := bounds t ht
  exact ⟨by linarith [R.1, e.2], by linarith [R.2, e.1]⟩

end
end MissingBit
