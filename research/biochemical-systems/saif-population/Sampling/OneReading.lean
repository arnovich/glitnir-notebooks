import Sampling.Readings
import Sampling.Recent

/-! # What one total reading can establish after a recent possible switch -/

namespace Sampling
open SAIF Readout Set Real Segment
noncomputable section

variable {a b T t u d : ℝ} {X Y : ℝ → State}

namespace Recent

theorem growth (w : Recent a b T X Y) (ht : t ∈ Icc a T) :
    26/35 * (Y t 1 - X t 1) ≤ qRate X Y t := by
  unfold qRate
  linarith only [w.precursorOrder ht, free_gap X Y t, w.orderRatio ht, w.cPos ht]

theorem qMono (w : Recent a b T X Y) : MonotoneOn (Q X Y) (Icc a T) := by
  intro t ht u hu tu
  have cmp : ∀ s ∈ Icc t u, Q X Y t - Q X Y s ≤ 0 := by
    refine w.fence (f := fun s => Q X Y t - Q X Y s)
      (w.sub ht).1 (w.sub hu).2 (by simp) ?_
    intro l r A B sub seg s hs
    have time := Icc_subset_Icc ht.1 hu.2 (sub hs)
    refine ⟨_, (seg.totalDiff s hs).const_sub _, ?_⟩
    intro _
    linarith only [w.growth time, w.freeOrder time]
  exact sub_nonpos.mp (cmp u ⟨tu, le_rfl⟩)

private theorem cUpper {l r A B : ℝ} (w : Recent a b T X Y) (seg : Segment X Y l r A B)
    (ht : t ∈ Icc l r) (time : t ∈ Icc a T) : cRate X Y A B t ≤ 26/5 := by
  have peak := SAIF.peak w.ha w.hx.run w.hx.before w.hx.after w.hx.material w.hx.controller
    t (w.sub time)
  have x := mul_le_mul peak (seg.vacancies t ht).2 (seg.vacancies t ht).1 (by norm_num)
  have y := mul_nonneg (seg.py t ht 1).1
    (sub_nonneg.mpr (show Y t 4 ≤ B from (seg.py t ht 4).2))
  have c := w.cPos time
  unfold cRate decay forcing Q C total vacant
  unfold vacant at x
  unfold C at c
  linarith only [x, y, c]

/-- At the time of a reading, squared free discrepancy is bounded
by fourteen times the total discrepancy. -/
theorem square (w : Recent a b T X Y) (ht : t ∈ Icc a T) :
    (Y t 1 - X t 1)^2 ≤ 14 * Q X Y t := by
  let D := fun u => C X Y u - Q X Y u
  have cmp : ∀ u ∈ Icc a T, D u * D u - 14 * Q X Y u ≤ 0 := by
    refine w.fence (f := fun u => D u * D u - 14 * Q X Y u)
      w.ha.1 w.stop (by simp [D, Q, C, total, w.initial]) ?_
    intro l r A B sub seg u hu
    have time := sub hu
    have dd : HasDerivWithinAt D (cRate X Y A B u - qRate X Y u) (Icc l r) u :=
      (seg.occDiff u hu).sub (seg.totalDiff u hu)
    refine ⟨_, (dd.mul dd).sub ((seg.totalDiff u hu).const_mul 14), ?_⟩
    intro _
    have eq : D u = Y u 1 - X u 1 := by unfold D; linarith only [free_gap X Y u]
    have pos : 0 ≤ D u := eq.symm ▸ sub_nonneg.mpr (w.freeOrder time)
    have cap : cRate X Y A B u - qRate X Y u ≤ 26/5 := by
      linarith only [w.cUpper seg hu time, w.growth time, w.freeOrder time]
    linarith only [eq, mul_le_mul_of_nonneg_right cap pos, w.growth time]
  rw [show Y t 1 - X t 1 = D t by unfold D; linarith only [free_gap X Y t], sq]
  exact sub_nonpos.mp (cmp t ht)

private theorem persists (w : Recent a b T X Y) (ht : t ∈ Icc a T) :
    ∀ u ∈ Icc t T, C X Y t * (1 - 29/5 * (u-t)) ≤ C X Y u := by
  let H := C X Y t
  have cmp : ∀ u ∈ Icc t T, H * (1 - 29/5 * (u-t)) - C X Y u ≤ 0 := by
    refine w.fence (f := fun u => H * (1 - 29/5 * (u-t)) - C X Y u)
      (w.sub ht).1 w.stop (by simp [H]) ?_
    intro l r A B sub seg u hu
    have ut := sub hu
    have time : u ∈ Icc a T := ⟨ht.1.trans ut.1, ut.2⟩
    have line := ((((hasDerivWithinAt_id u (Icc l r)).sub_const t).const_mul
      (29/5)).const_sub 1).const_mul H
    refine ⟨_, line.sub (seg.occDiff u hu), ?_⟩
    intro ex
    have pos : 0 ≤ H * (u-t) := mul_nonneg (w.cPos ht) (sub_nonneg.mpr ut.1)
    linarith only [ex, w.cSlope seg hu time, pos]
  exact fun u hu => sub_nonpos.mp (cmp u hu)

theorem delay (w : Recent a b T X Y) (ht : t ∈ Icc a T) (hd : d ∈ Ioc (0 : ℝ) (1/10))
    (endpt : t+d = T) :
    (Y t 1 - X t 1) * gain d ≤ (1+d) * Q X Y T := by
  let H := C X Y t
  have cmp : ∀ u ∈ Icc t T, H * gain (u-t) - (u-t) * Q X Y T - Q X Y u ≤ 0 := by
    refine w.fence (f := fun u => H * gain (u-t) - (u-t) * Q X Y T - Q X Y u)
      (w.sub ht).1 w.stop (by simp [gain, w.qPos ht]) ?_
    intro l r A B sub seg u hu
    have ut := sub hu
    have time : u ∈ Icc a T := ⟨ht.1.trans ut.1, ut.2⟩
    have dt := (hasDerivWithinAt_id u (Icc l r)).sub_const t
    have dg := ((dt.const_mul (4/5)).mul (((dt.const_mul (29/10)).const_sub 1))).const_mul H
    refine ⟨_, (dg.sub (dt.mul_const (Q X Y T))).sub (seg.totalDiff u hu), ?_⟩
    intro _
    unfold H qRate
    simp only [id_eq]
    linarith only [w.persists ht u ut, w.precursorOrder time,
      w.qMono time ⟨ht.1.trans ht.2, le_rfl⟩ ut.2]
  have low := cmp T ⟨ht.2, le_rfl⟩
  rw [show T-t = d by linarith] at low
  have upper : Y t 1 - X t 1 ≤ H := by unfold H; linarith only [free_gap X Y t, w.qPos ht]
  linarith only [low, mul_le_mul_of_nonneg_right upper (gain_pos hd).le]

/-- The extra occupancy cannot grow past the second switch. -/
theorem occBound (w : Recent a b T X Y) : ∀ t ∈ Icc a T, C X Y t ≤ 26/5 * (b-a) := by
  have ramp : ∀ u ∈ Icc a T, C X Y u - 26/5 * (u-a) ≤ 0 := by
    refine w.fence (f := fun u => C X Y u - 26/5 * (u-a))
      w.ha.1 w.stop (by simp [C, w.initial]) ?_
    intro l r A B sub seg u hu
    have line := ((hasDerivWithinAt_id u (Icc l r)).sub_const a).const_mul (26/5)
    refine ⟨_, (seg.occDiff u hu).sub line, ?_⟩
    intro _
    linarith only [w.cUpper seg hu (sub hu)]
  intro t ht
  rcases le_total t b with early | late
  · linarith only [ramp t ht, early]
  have sub : Icc b T ⊆ Icc a T := Icc_subset_Icc w.order le_rfl
  have left : Icc b T ⊆ Icc a (100 : ℝ) := Icc_subset_Icc w.order w.stop
  have right : Icc b T ⊆ Icc b (100 : ℝ) := Icc_subset_Icc le_rfl w.stop
  have seg : Segment X Y b T 2 2 :=
    ⟨fun u hu => (w.hx.run.right u (left hu)).mono left,
     fun u hu => (w.hy.run.right u (right hu)).mono right,
     fun u hu => w.hx.after u (left hu), fun u hu => w.hy.after u (right hu),
     le_rfl, by norm_num, le_rfl⟩
  refine ceiling (f := C X Y) (d := cRate X Y 2 2)
    (sub_nonpos.mp (ramp b ⟨w.order, late.trans ht.2⟩)) seg.occDiff ?_ t ⟨late, ht.2⟩
  intro u hu _
  have low := w.cPos (sub hu)
  have imp := mul_le_mul_of_nonneg_left (w.orderRatio (sub hu)) (seg.vacancies u hu).1
  unfold cRate decay forcing
  linarith only [imp, low, mul_nonneg (seg.vacancies u hu).1 low,
    mul_nonneg (seg.py u hu 1).1 low]

/-- Short-time upper bound used to construct indistinguishable histories
even past the second change. -/
theorem smallSignal (w : Recent a b T X Y) (ht : t ∈ Icc (0 : ℝ) T) (at' : a ≤ T) :
    |Q X Y t| ≤ 5 * (b-a) * (T-a) := by
  have span := sub_nonneg.mpr w.order
  have width := sub_nonneg.mpr at'
  rcases le_total t a with before | after
  · simp only [Q, total, w.sharedStart ⟨ht.1, before⟩, sub_self, abs_zero]
    positivity
  have time : t ∈ Icc a T := ⟨after, ht.2⟩
  rw [abs_of_nonneg (w.qPos time)]
  have endpt : T ∈ Icc a T := ⟨at', le_rfl⟩
  have high := w.upper (by positivity) w.occBound T endpt
  linarith only [high, w.qMono time endpt ht.2, mul_nonneg span width]

end Recent
end
end Sampling
