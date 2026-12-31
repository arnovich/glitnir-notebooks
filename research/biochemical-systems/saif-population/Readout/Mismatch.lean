import Readout.Basic

/-! # How much can a difference in switch timing hide?

Write Δ for the earlier run minus the later one. Only the earlier run
has sites during the interval under study. If the total signals differ by
at most ε, then Δy ≤ ε. This one-sided inequality suffices to control the
supply deficit. No differentiated measurements are needed.
-/

namespace Readout
open Set SAIF Real

/-- A common starting state, with the load on in X and off in Y. -/
structure Mismatch (a b ε : ℝ) (X Y : ℝ → State) : Prop where
  loaded : solves 2 a b X
  unloaded : solves 0 a b Y
  px : ∀ t ∈ Icc a b, physical 2 (X t)
  py : ∀ t ∈ Icc a b, physical 0 (Y t)
  peak : ∀ t ∈ Icc a b, X t 1 ≤ 13/5
  same : X a = Y a
  empty : X a 4 = 0
  error : 0 ≤ ε
  close : ∀ t ∈ Icc a b, |total X t - total Y t| ≤ ε

namespace Mismatch
variable {a b ε : ℝ} {X Y : ℝ → State}

private theorem off (w : Mismatch a b ε X Y) (t : ℝ) (ht : t ∈ Icc a b) :
    Y t 4 = 0 := le_antisymm (w.py t ht 4).2 (w.py t ht 4).1

private theorem input_le (w : Mismatch a b ε X Y) (t : ℝ) (ht : t ∈ Icc a b) :
    X t 1 - Y t 1 ≤ ε := by
  have high := (abs_le.mp (w.close t ht)).2
  unfold total at high
  linarith [w.off t ht, (w.px t ht 4).1]

/-- Subtracting the controller equations removes the pairing rate. -/
private theorem difference_le (w : Mismatch a b ε X Y) :
    ∀ t ∈ Icc a b, X t 3 - X t 2 - (Y t 3 - Y t 2) ≤ ε * (t-a) := by
  have cmp : ∀ t ∈ Icc a b, X t 3 - X t 2 - (Y t 3 - Y t 2) - ε * (t-a) ≤ 0 := by
    apply ceiling (f := fun t => X t 3 - X t 2 - (Y t 3 - Y t 2) - ε * (t-a))
      (d := fun t => field 2 (X t) 3 - field 2 (X t) 2 -
        (field 0 (Y t) 3 - field 0 (Y t) 2) - ε * 1)
    · simp [w.same]
    · intro t ht
      have dx := hasDerivWithinAt_pi.mp (w.loaded t ht)
      have dy := hasDerivWithinAt_pi.mp (w.unloaded t ht)
      exact (((dx 3).sub (dx 2)).sub ((dy 3).sub (dy 2))).sub
        (((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul ε)
    · intro t ht ex
      simp only [field, Matrix.cons_val]
      linarith [w.input_le t ht, mul_nonneg w.error (sub_nonneg.mpr ht.1)]
  exact fun t ht => sub_nonpos.mp (cmp t ht)

/-- If Δz₂ exceeds the same ramp, Δz₁ must be positive as well. Pairing
is then stronger in X and cannot increase the sensor discrepancy. -/
private theorem sensor_le (w : Mismatch a b ε X Y) :
    ∀ t ∈ Icc a b, X t 3 - Y t 3 ≤ ε * (t-a) := by
  have cmp : ∀ t ∈ Icc a b, X t 3 - Y t 3 - ε * (t-a) ≤ 0 := by
    apply ceiling (f := fun t => X t 3 - Y t 3 - ε * (t-a))
      (d := fun t => field 2 (X t) 3 - field 0 (Y t) 3 - ε * 1)
    · simp [w.same]
    · intro t ht
      have dx := hasDerivWithinAt_pi.mp (w.loaded t ht)
      have dy := hasDerivWithinAt_pi.mp (w.unloaded t ht)
      exact ((dx 3).sub (dy 3)).sub
        (((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul ε)
    · intro t ht ex
      have le₁ : Y t 2 ≤ X t 2 := by linarith [w.difference_le t ht]
      have le₂ : Y t 3 ≤ X t 3 := by linarith [mul_nonneg w.error (sub_nonneg.mpr ht.1)]
      have prod := mul_le_mul le₁ le₂ (w.py t ht 3).1 (w.px t ht 2).1
      simp only [field, Matrix.cons_val]
      linarith [w.input_le t ht]
  exact fun t ht => sub_nonpos.mp (cmp t ht)

/-- On nonnegative inputs the decreasing supply law has slope magnitude
at most α/κ, which is less than 22. -/
private theorem supply_gap {p q : State} {m : ℝ}
    (hp : 0 ≤ p 3) (hq : 0 ≤ q 3) (hm : 0 ≤ m) (gap : p 3 - q 3 ≤ m) :
    control q - control p ≤ 22*m := by
  have kp := add_pos_of_pos_of_nonneg kappa_pos hp
  have kq := add_pos_of_pos_of_nonneg kappa_pos hq
  have prod := mul_le_mul (le_add_of_nonneg_right hp : kappa ≤ kappa + p 3)
    (le_add_of_nonneg_right hq) kappa_pos.le kp.le
  have bound : alpha * kappa ≤ 22 * (kappa*kappa) := by norm_num [alpha, kappa]
  have size := bound.trans (mul_le_mul_of_nonneg_left prod (by norm_num))
  unfold SAIF.control
  rw [div_sub_div _ _ kq.ne' kp.ne']
  apply (div_le_iff₀ (mul_pos kq kp)).mpr
  linarith only [mul_le_mul_of_nonneg_left gap (mul_pos alpha_pos kappa_pos).le,
    mul_le_mul_of_nonneg_right size hm]

private theorem precursor_le (w : Mismatch a b ε X Y) (hab : a ≤ b) :
    ∀ t ∈ Icc a b, Y t 0 - X t 0 ≤ 22 * (ε * (b-a)) := by
  have pos := mul_nonneg w.error (sub_nonneg.mpr hab)
  apply ceiling (f := fun t => Y t 0 - X t 0)
    (d := fun t => field 0 (Y t) 0 - field 2 (X t) 0)
  · rw [w.same, sub_self]
    positivity
  · intro t ht
    exact (hasDerivWithinAt_pi.mp (w.unloaded t ht) 0).sub
      (hasDerivWithinAt_pi.mp (w.loaded t ht) 0)
  · intro t ht ex
    change control (Y t) - Y t 0 - (control (X t) - X t 0) ≤ _
    have bound := supply_gap (w.px t ht 3).1 (w.py t ht 3).1 pos
      ((w.sensor_le t ht).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) w.error))
    linarith

/-- The comparison function c²−2Bc−13Δq cannot rise above 13ε.
There c exceeds B, and c' ≤ 5.2 exactly offsets the rate 0.8c in Δq'. -/
private theorem quadratic (w : Mismatch a b ε X Y) (hab : a ≤ b) {B : ℝ}
    (scale : B = 5/4 * (ε + 22 * (ε * (b-a)))) :
    ∀ t ∈ Icc a b, X t 4 * X t 4 - 2*B*X t 4 - 13*(total X t - total Y t) ≤ 13*ε := by
  let dx (t : ℝ) := X t 0 - total X t + 4/5 * X t 4
  let dy (t : ℝ) := Y t 0 - total Y t + 4/5 * Y t 4
  apply ceiling (f := fun t => X t 4 * X t 4 - 2*B*X t 4 - 13*(total X t - total Y t))
    (d := fun t => field 2 (X t) 4 * X t 4 + X t 4 * field 2 (X t) 4 -
      2*B*field 2 (X t) 4 - 13*(dx t - dy t))
  · rw [w.empty, show total X a = total Y a by simp [total, w.same]]
    linarith [w.error]
  · intro t ht
    have dc := hasDerivWithinAt_pi.mp (w.loaded t ht) 4
    exact ((dc.mul dc).sub (dc.const_mul (2*B))).sub
      (((total_rate w.loaded ht).sub (total_rate w.unloaded ht)).const_mul 13)
  · intro t ht ex
    obtain ⟨neg, pos⟩ := abs_le.mp (w.close t ht)
    have hc := (w.px t ht 4).1
    have hb : 0 ≤ B := by rw [scale]; have := w.error; have := sub_nonneg.mpr hab; positivity
    have high : B ≤ X t 4 := by
      by_contra! low
      linarith only [ex, neg, mul_nonneg hb hc, mul_le_mul_of_nonneg_right low.le hc]
    have cap : field 2 (X t) 4 ≤ 26/5 := by
      change X t 1 * (2 - X t 4) - X t 4 - X t 4/5 ≤ _
      linarith [w.peak t ht, mul_nonneg (w.px t ht 1).1 hc]
    have growth : 4/5*(X t 4 - B) ≤ dx t - dy t := by
      unfold dx dy
      linarith only [w.precursor_le hab t ht, w.off t ht, scale, pos]
    linarith only [growth, mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr high)]

/-- The square-root term is independent of the duration of the mismatch.
Only the linear term in the error grows with that duration. -/
theorem hidden_occupancy (w : Mismatch a b ε X Y) (hab : a ≤ b) :
    X b 4 ≤ 5/2 * (ε + 22 * (ε * (b-a))) + √(26*ε) := by
  let B := 5/4 * (ε + 22 * (ε * (b-a)))
  have hb : 0 ≤ B := by unfold B; have := w.error; have := sub_nonneg.mpr hab; positivity
  have endpt : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have bound : X b 4 * (X b 4 - 2*B) ≤ 26*ε := by
    linarith only [w.quadratic hab (B := B) rfl b endpt, (abs_le.mp (w.close b endpt)).2]
  have lt : X b 4 - 2*B ≤ √(26*ε) := by
    by_contra! large
    have pos := (Real.sqrt_nonneg (26*ε)).trans_lt large
    have big := mul_self_lt_mul_self (Real.sqrt_nonneg _) large
    rw [← sq, Real.sq_sqrt (mul_nonneg (by norm_num) w.error)] at big
    linarith only [bound, big, mul_nonneg hb pos.le]
  unfold B at lt
  linarith

end Mismatch
end Readout
