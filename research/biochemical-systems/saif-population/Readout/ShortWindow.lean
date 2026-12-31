import Readout.Basic

/-! # Two continuations of a common state

Write s for elapsed time since the earlier switch. The discrepancy of
precursor levels is at most 3.2s. The discrepancy of totals then grows
at most quadratically, even while the free levels separate linearly.
-/

namespace Readout
open Set SAIF

/-- A rate comparison needed only above the proposed bound. -/
private theorem below {a b : ℝ} {f d g e : ℝ → ℝ}
    (start : f a ≤ g a)
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (dg : ∀ t ∈ Icc a b, HasDerivWithinAt g (e t) (Icc a b) t)
    (rate : ∀ t ∈ Icc a b, g t < f t → d t ≤ e t) :
    ∀ t ∈ Icc a b, f t ≤ g t := by
  have cmp := ceiling (f := f - g) (d := d - e) (u := 0)
    (sub_nonpos.mpr start) (fun t ht => (df t ht).sub (dg t ht))
    (fun t ht ex => sub_nonpos.mpr (rate t ht (sub_pos.mp ex)))
  exact fun t ht => sub_nonpos.mp (cmp t ht)

/-- Compare with a line through height A at the left endpoint. -/
private theorem line {a b A k : ℝ} {f d : ℝ → ℝ}
    (start : f a ≤ A)
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (rate : ∀ t ∈ Icc a b, A + k * (t - a) < f t → d t ≤ k) :
    ∀ t ∈ Icc a b, f t ≤ A + k * (t - a) := by
  refine below (g := fun t => A + k * (t - a)) (e := fun _ => k)
    (by simpa) df ?_ rate
  intro t _
  have dl := (((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul k).const_add A
  rw [mul_one] at dl
  exact dl

/-- Compare with a parabola having zero initial slope. -/
private theorem parabola {a b A k : ℝ} {f d : ℝ → ℝ}
    (start : f a ≤ A)
    (df : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (rate : ∀ t ∈ Icc a b, A + k * (t - a)^2 < f t → d t ≤ 2 * k * (t - a)) :
    ∀ t ∈ Icc a b, f t ≤ A + k * (t - a)^2 := by
  refine below (g := fun t => A + k * (t - a)^2) (e := fun t => 2 * k * (t - a))
    (by simpa) df ?_ rate
  intro t _
  have dx := (hasDerivWithinAt_id t (Icc a b)).sub_const a
  rw [show 2 * k * (t - a) = k * (1 * (t - a) + (t - a) * 1) by ring]
  simp only [sq]
  exact ((dx.mul dx).const_mul k).const_add A

/-- A short interval after an upward crossing, starting with empty sites. -/
structure Window (X : ℝ → State) (L a h : ℝ) : Prop where
  lag : h ∈ Ioc (0 : ℝ) (1/20)
  sol : solves L a (a+h) X
  box : ∀ t ∈ Icc a (a+h), physical L (X t)
  free : ∀ t ∈ Icc a (a+h), X t 1 ≤ 13/5
  hit : X a 1 = 9/5 + 4/5*h
  precursor : X a 1 ≤ X a 0
  empty : X a 4 = 0

namespace Window
variable {X Y : ℝ → State} {L a h : ℝ}

private theorem diff (W : Window X L a h) (i : Fin 5) (t : ℝ) (ht : t ∈ Icc a (a+h)) :
    HasDerivWithinAt (fun s => X s i) (field L (X t) i) (Icc a (a+h)) t :=
  hasDerivWithinAt_pi.mp (W.sol t ht) i

private theorem cap (W : Window X L a h) (t : ℝ) (ht : t ∈ Icc a (a+h)) :
    X t 0 ≤ 16/5 :=
  (show X t 0 ≤ alpha from (W.box t ht 0).2).trans (by norm_num [alpha])

private theorem bound_sites (W : Window X 2 a h) {B : ℝ}
    (height : ∀ t ∈ Icc a (a+h), X t 1 ≤ B) :
    ∀ t ∈ Icc a (a+h), X t 4 ≤ 2*B*(t-a) := by
  have lin := line (k := 2*B) W.empty.le (W.diff 4) (by
    intro t ht _
    change X t 1 * (2 - X t 4) - X t 4 - X t 4 / 5 ≤ _
    have hp := W.box t ht
    linarith [height t ht, (hp 4).1, mul_nonneg (hp 1).1 (hp 4).1])
  simpa only [zero_add] using lin

/-- First bound occupancy using the global peak. Then improve both bounds. -/
private theorem loaded_bounds (W : Window X 2 a h) :
    (∀ t ∈ Icc a (a+h), X t 1 ≤ 46/25) ∧
    (∀ t ∈ Icc a (a+h), X t 4 ≤ 92/25*(t-a)) := by
  have capY : ∀ t ∈ Icc a (a+h), X t 1 ≤ 46/25 := by
    refine ceiling (by linarith [W.hit, W.lag.2]) (W.diff 1) ?_
    intro t ht big
    have hc : X t 4 ≤ 13/50 :=
      by linarith [W.bound_sites W.free t ht, ht.2, W.lag.2]
    have prod := mul_le_mul (W.free t ht) hc (W.box t ht 4).1 (by norm_num)
    change X t 0 - X t 1 - (X t 1 * (2 - X t 4) - X t 4) ≤ 0
    linarith [W.cap t ht]
  exact ⟨capY, fun t ht => by linarith [W.bound_sites capY t ht]⟩

/-- The newly loaded output has left the band at the later switch. -/
theorem falls (W : Window X 2 a h) : X (a+h) 1 ≤ 9/5 - 7/10*h := by
  obtain ⟨hy, hc⟩ := W.loaded_bounds
  have fall := line (k := -(3/2)) W.hit.le (W.diff 1) (by
    intro t ht big
    have room : X t 4 ≤ 23/125 := by linarith [hc t ht, ht.2, W.lag.2]
    have prod := mul_le_mul (hy t ht) room (W.box t ht 4).1 (by norm_num)
    change X t 0 - X t 1 - (X t 1 * (2 - X t 4) - X t 4) ≤ _
    linarith [W.cap t ht, ht.2, W.lag.2])
  linarith [fall (a+h) ⟨by linarith [W.lag.1], le_rfl⟩]

private theorem no_sites (W : Window X 0 a h) (t : ℝ) (ht : t ∈ Icc a (a+h)) :
    X t 4 = 0 := le_antisymm (W.box t ht 4).2 (W.box t ht 4).1

/-- Without the load, y can only dip quadratically below the crossing. -/
theorem stays (W : Window X 0 a h) : X (a+h) 1 ∈ Icc (9/5 + 7/10*h) (11/5) := by
  have endpt : a+h ∈ Icc a (a+h) := ⟨by linarith [W.lag.1], le_rfl⟩
  have slow := line (f := fun t => -X t 0) (d := fun t => -field 0 (X t) 0)
    (k := 16/5) (neg_le_neg W.precursor) (fun t ht => (W.diff 0 t ht).neg) (by
      intro t ht _
      change -(control (X t) - X t 0) ≤ _
      linarith [W.cap t ht, (control_range (W.box t ht 3).1).1])
  have lower := parabola (f := fun t => -X t 1) (d := fun t => -field 0 (X t) 1)
    (k := 8/5) (A := -X a 1) le_rfl (fun t ht => (W.diff 1 t ht).neg) (by
      intro t ht big
      simp only [field, flux, W.no_sites t ht, sub_zero, mul_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [slow t ht, sq_nonneg (t-a)])
  have upper := line (k := 16/5) W.hit.le (W.diff 1) (by
    intro t ht _
    simp only [field, flux, W.no_sites t ht, sub_zero, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [W.cap t ht, (W.box t ht 1).1])
  have low := lower (a+h) endpt
  rw [add_sub_cancel_left, sq] at low
  exact ⟨by linarith [W.hit, W.lag.1, mul_le_mul_of_nonneg_left W.lag.2 W.lag.1.le],
    by linarith [upper (a+h) endpt, W.lag.2]⟩

private theorem precursor_gap {K : ℝ} (W : Window X L a h) (V : Window Y K a h)
    (same : X a = Y a) :
    ∀ t ∈ Icc a (a+h), X t 0 - Y t 0 ≤ 16/5*(t-a) := by
  have cmp := line (f := fun t => X t 0 - Y t 0)
    (d := fun t => field L (X t) 0 - field K (Y t) 0)
    (A := 0) (k := 16/5) (by simp [same])
    (fun t ht => (W.diff 0 t ht).sub (V.diff 0 t ht)) (by
      intro t ht ex
      change control (X t) - X t 0 - (control (Y t) - Y t 0) ≤ _
      have bound := (control_range (W.box t ht 3).1).2
      unfold alpha at bound
      linarith [ht.1, (control_range (V.box t ht 3).1).1])
  simpa only [zero_add] using cmp

/-- The extra contribution to the total rate is proportional to the
occupied pool, which starts at zero. -/
private theorem total_gap {K : ℝ} (W : Window X L a h) (V : Window Y K a h)
    (same : X a = Y a)
    (occ : ∀ t ∈ Icc a (a+h), X t 4 ≤ 92/25*(t-a)) :
    ∀ t ∈ Icc a (a+h), total X t - total Y t ≤ 16/5*(t-a)^2 := by
  have cmp := parabola (f := fun t => total X t - total Y t)
    (d := fun t => X t 0 - total X t + 4/5 * X t 4 - (Y t 0 - total Y t + 4/5 * Y t 4))
    (A := 0) (k := 16/5) (by simp [total, same])
    (fun _ ht => (total_rate W.sol ht).sub (total_rate V.sol ht)) (by
      intro t ht ex
      linarith [W.precursor_gap V same t ht, occ t ht, (V.box t ht 4).1,
        sq_nonneg (t-a), ht.1])
  simpa only [zero_add] using cmp

/-- Uniform in all times up to and including the second switch. -/
theorem close (W : Window X 2 a h) (V : Window Y 0 a h) (same : X a = Y a) :
    ∀ t ∈ Icc a (a+h), |total X t - total Y t| ≤ 16/5*h^2 := by
  intro t ht
  have upper := W.total_gap V same W.loaded_bounds.2 t ht
  have lower := V.total_gap W same.symm
    (fun u hu => by rw [V.no_sites u hu]; linarith [hu.1]) t ht
  have mono := pow_le_pow_left₀ (sub_nonneg.mpr ht.1) (by linarith [ht.2] : t-a ≤ h) 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Window
end Readout
