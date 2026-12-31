import Sampling.Comparison

/-! # A short-time estimate for the precursor

Each of the controller coordinates and the precursor has the same
field on both sides of a change in capacity. A one-sided input bound
K gives a precursor deficit of at most 11 K times elapsed time squared.
-/

namespace Sampling
open SAIF Readout Set

variable {a b s T K : ℝ} {X Y : ℝ → State}

/-- Pair the controller rates in either switch order. -/
private theorem both (p : Pair a b X Y ∨ Pair b a Y X) {f : ℝ → ℝ}
    (hs : 0 ≤ s) (hT : T ≤ 100) (initial : f s ≤ 0)
    (step : ∀ l r A B : ℝ, Icc l r ⊆ Icc s T → solves A l r X → solves B l r Y →
      ∀ t ∈ Icc l r, ∃ d : ℝ, HasDerivWithinAt f d (Icc l r) t ∧ (0 < f t → d ≤ 0)) :
    ∀ t ∈ Icc s T, f t ≤ 0 := by
  rcases p with first | second
  · exact first.fence hs hT initial (fun l r A B sub seg => step l r A B sub seg.x seg.y)
  exact second.fence hs hT initial (fun l r A B sub seg => step l r B A sub seg.y seg.x)

private theorem sensor_ramp (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (p : Pair a b X Y ∨ Pair b a Y X)
    (same : X s = Y s) (hs : 0 ≤ s) (hT : T ≤ 100) (hk : 0 ≤ K)
    (input : ∀ t ∈ Icc s T, X t 1 - Y t 1 ≤ K) :
    ∀ t ∈ Icc s T, X t 3 - Y t 3 - K * (t-s) ≤ 0 := by
  have ctrl : ∀ t ∈ Icc s T, X t 3 - X t 2 - (Y t 3 - Y t 2) - K * (t-s) ≤ 0 := by
    refine both (f := fun t => X t 3 - X t 2 - (Y t 3 - Y t 2) - K * (t-s))
      p hs hT (by simp [same]) ?_
    intro l r A B sub x y t ht
    have dx := hasDerivWithinAt_pi.mp (x t ht)
    have dy := hasDerivWithinAt_pi.mp (y t ht)
    have ramp := ((hasDerivWithinAt_id t (Icc l r)).sub_const s).const_mul K
    refine ⟨_, (((dx 3).sub (dx 2)).sub ((dy 3).sub (dy 2))).sub ramp, ?_⟩
    intro ex
    simp only [field, Matrix.cons_val]
    linarith only [input t (sub ht), ex, mul_nonneg hk (sub_nonneg.mpr (sub ht).1)]
  refine both (f := fun t => X t 3 - Y t 3 - K * (t-s)) p hs hT (by simp [same]) ?_
  intro l r A B sub x y t ht
  have dx := hasDerivWithinAt_pi.mp (x t ht) 3
  have dy := hasDerivWithinAt_pi.mp (y t ht) 3
  have ramp := ((hasDerivWithinAt_id t (Icc l r)).sub_const s).const_mul K
  refine ⟨_, (dx.sub dy).sub ramp, ?_⟩
  intro ex
  have time := sub ht
  have physical := Icc_subset_Icc hs hT time
  have more : Y t 2 ≤ X t 2 := by linarith only [ctrl t time, ex]
  have high : Y t 3 ≤ X t 3 := by linarith only [ex, mul_nonneg hk (sub_nonneg.mpr time.1)]
  have prod := mul_le_mul more high (hy.nonnegative t physical 3) (hx.nonnegative t physical 2)
  simp only [field, Matrix.cons_val]
  linarith only [prod, high, input t time]

/-- Supply is decreasing in the sensor. Its slope magnitude on the
physical half-line is bounded by 22. -/
private theorem supply_ramp {p q : State} {m : ℝ}
    (hp : 0 ≤ p 3) (hq : 0 ≤ q 3) (hm : 0 ≤ m) (gap : p 3 - q 3 ≤ m) :
    SAIF.control q - SAIF.control p ≤ 22*m := by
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

theorem precursor_ramp (hx : ResourceBounds a X) (hy : ResourceBounds b Y)
    (p : Pair a b X Y ∨ Pair b a Y X)
    (same : X s = Y s) (hs : 0 ≤ s) (hT : T ≤ 100) (hk : 0 ≤ K)
    (input : ∀ t ∈ Icc s T, X t 1 - Y t 1 ≤ K) :
    ∀ t ∈ Icc s T, Y t 0 - X t 0 ≤ 11 * K * (t-s)^2 := by
  have cmp : ∀ t ∈ Icc s T, Y t 0 - X t 0 - 11 * K * (t-s)^2 ≤ 0 := by
    refine both (f := fun t => Y t 0 - X t 0 - 11 * K * (t-s)^2)
      p hs hT (by simp [same]) ?_
    intro l r A B sub x y t ht
    have dy := hasDerivWithinAt_pi.mp (y t ht) 0
    have dx := hasDerivWithinAt_pi.mp (x t ht) 0
    have dt := (hasDerivWithinAt_id t (Icc l r)).sub_const s
    have ramp : HasDerivWithinAt (fun u => 11 * K * (u-s)^2)
        (11 * K * (1 * (t-s) + (t-s) * 1)) (Icc l r) t := by
      simp only [sq]
      exact (dt.mul dt).const_mul (11*K)
    refine ⟨_, (dy.sub dx).sub ramp, ?_⟩
    intro ex
    have time := sub ht
    have full := Icc_subset_Icc hs hT time
    have low := supply_ramp (hx.nonnegative t full 3) (hy.nonnegative t full 3)
      (mul_nonneg hk (sub_nonneg.mpr time.1))
      (sub_nonpos.mp (sensor_ramp hx hy p same hs hT hk input t time))
    change SAIF.control (Y t) - Y t 0 - (SAIF.control (X t) - X t 0) - _ ≤ _
    linarith only [low, ex, mul_nonneg hk (sq_nonneg (t-s))]
  exact fun t ht => sub_nonpos.mp (cmp t ht)

end Sampling
