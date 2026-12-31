import Sampling.Data

/-! # Current and retrospective estimates

The shifted occupancy difference R has bounded upward speed and cannot
decay faster than rate 5.8. The first property gives a square-root
estimate at a measurement. The second gives linear sensitivity to noise
with a strictly positive delay.
-/

namespace Sampling
open SAIF Readout Set Real Segment
noncomputable section

/-- Integrated lower ramp for a delayed observation. Use d in (0,0.1]. -/
def gain (d : ℝ) := 4/5 * d * (1 - 29/10 * d)

/-- Bound on Z(T)−Z(s), retaining the initial value of the weight. -/
def drift (s T η h : ℝ) :=
  2*η + 2/3 * (1 - exp (-(4 * (T-s)))) * budget s T η h

def current (s T η h : ℝ) :=
  let E := budget s T η h
  max (9/7 * E) (8/21 * E + √((13 + 12*E) * (2*η + 2/3*E)))

def delayed (s T η h d : ℝ) :=
  let E := budget s T η h
  max (9/7 * E) (8/21 * E + drift s T η h / gain d)

variable {a b s T M η h t d : ℝ} {X Y : ℝ → State}

namespace Envelope

private theorem upwards (e : Envelope a b s T M X Y) {l r A B u : ℝ}
    (h : Segment X Y l r A B) (hu : u ∈ Icc l r) (time : u ∈ Icc s T) :
    cRate X Y A B u + 2/7 * (4 * W s M u) ≤ 26/5 + 24/5 * W s M T := by
  have vac := h.vacancies u hu
  have peak := e.peakY u (e.sub time)
  have dn : 0 ≤ decay X Y A u := by unfold decay; linarith [vac.1, (h.py u hu 1).1]
  have dp : decay X Y A u ≤ 29/5 := by unfold decay; linarith [vac.2]
  have f : forcing Y A B u ≤ 26/5 := by
    have le : A-B ≤ 2 := by linarith [h.high, h.low]
    unfold forcing
    linarith only [mul_le_mul_of_nonneg_right le (h.py u hu 1).1, peak]
  have nonneg := mul_nonneg dn (e.rNonneg u time)
  unfold R at nonneg
  have v := mul_le_mul_of_nonneg_left (abs_le.mp (e.fits u time)).2 vac.1
  unfold cRate
  linarith only [v, mul_le_mul_of_nonneg_right vac.2 (e.pos u), nonneg,
    mul_le_mul_of_nonneg_right dp (e.pos u), f, wMono s e.nonneg time.2]

/-- Compare R² to a multiple of Z at every point of the covered interval. -/
theorem square (e : Envelope a b s T M X Y) (ht : t ∈ Icc s T) :
    R X Y s M t ^ 2 ≤ (13 + 12 * W s M T) * Z X Y s M t := by
  let k := 13 + 12 * W s M T
  have kp : 0 ≤ k := by unfold k; linarith [e.pos T]
  have cmp : ∀ u ∈ Icc s T, R X Y s M u * R X Y s M u - k * Z X Y s M u ≤ 0 := by
    refine e.fence (f := fun u => R X Y s M u * R X Y s M u - k * Z X Y s M u)
      e.start.1 e.stop ?_ ?_
    · unfold k R Z Q C total
      rw [e.same]
      linarith only [e.pos s, sq_nonneg (W s M s),
        mul_le_mul_of_nonneg_right (wMono s e.nonneg (ht.1.trans ht.2)) (e.pos s)]
    intro l r A B sub h u hu
    have time := sub hu
    have dr := (h.occDiff u hu).add ((wDiff s M u _).const_mul (2/7))
    have dz := (h.totalDiff u hu).add ((wDiff s M u _).const_mul (2/3))
    refine ⟨_, (dr.mul dr).sub (dz.const_mul k), ?_⟩
    intro _
    have up := mul_le_mul_of_nonneg_right (e.upwards h hu time) (e.rNonneg u time)
    have low := mul_le_mul_of_nonneg_left (e.zSlope u time) kp
    unfold k at low ⊢
    unfold R at low up
    simp only [Pi.add_apply]
    linarith only [up, low]
  rw [sq]
  exact sub_nonpos.mp (cmp t ht)

private theorem persists (e : Envelope a b s T M X Y) (ht : t ∈ Icc s T) :
    ∀ u ∈ Icc t T, R X Y s M t * (1 - 29/5 * (u-t)) ≤ R X Y s M u := by
  let H := R X Y s M t
  have cmp : ∀ u ∈ Icc t T, H * (1 - 29/5 * (u-t)) - R X Y s M u ≤ 0 := by
    refine e.fence (f := fun u => H * (1 - 29/5 * (u-t)) - R X Y s M u)
      (e.sub ht).1 e.stop (by simp [H]) ?_
    intro l r A B sub h u hu
    have ut := sub hu
    have time : u ∈ Icc s T := ⟨ht.1.trans ut.1, ut.2⟩
    have line := ((((hasDerivWithinAt_id u (Icc l r)).sub_const t).const_mul
      (29/5)).const_sub 1).const_mul H
    have dr := (h.occDiff u hu).add ((wDiff s M u _).const_mul (2/7))
    refine ⟨_, line.sub dr, ?_⟩
    intro ex
    have dp : decay X Y A u ≤ 29/5 := by
      unfold decay
      linarith [(h.vacancies u hu).2, e.peakY u (e.sub time)]
    have low := mul_le_mul_of_nonneg_right dp (e.rNonneg u time)
    have pos : 0 ≤ H * (u-t) := mul_nonneg (e.rNonneg t ht) (sub_nonneg.mpr ut.1)
    linarith only [ex, e.rSlope h hu time, low, pos]
  exact fun u hu => sub_nonpos.mp (cmp u hu)

/-- Integrate the lower ramp for R from a query t to any later point u.
The estimate is useful before the ramp has accumulated too much decay. -/
theorem lookahead (e : Envelope a b s T M X Y) (ht : t ∈ Icc s T) :
    ∀ u ∈ Icc t T, R X Y s M t * gain (u-t) ≤ Z X Y s M u - Z X Y s M t := by
  let H := R X Y s M t
  have cmp : ∀ u ∈ Icc t T, H * gain (u-t) - (Z X Y s M u - Z X Y s M t) ≤ 0 := by
    refine e.fence (f := fun u => H * gain (u-t) - (Z X Y s M u - Z X Y s M t))
      (e.sub ht).1 e.stop (by simp [gain]) ?_
    intro l r A B sub h u hu
    have ut := sub hu
    have time : u ∈ Icc s T := ⟨ht.1.trans ut.1, ut.2⟩
    have dt := (hasDerivWithinAt_id u (Icc l r)).sub_const t
    have dg := ((dt.const_mul (4/5)).mul (((dt.const_mul (29/10)).const_sub 1))).const_mul H
    have dz := (h.totalDiff u hu).add ((wDiff s M u _).const_mul (2/3))
    refine ⟨_, dg.sub (dz.sub_const (Z X Y s M t)), ?_⟩
    intro _
    unfold H
    simp only [id_eq]
    linarith only [e.persists ht u ut, e.zSlope u time]
  exact fun u hu => sub_nonpos.mp (cmp u hu)

theorem zDrift (e : Envelope a b s T M X Y) (st : s ≤ T)
    (bound : W s M T ≤ budget s T η h) (D : Data X Y s T η h) :
    Z X Y s M T - Z X Y s M s ≤ drift s T η h := by
  have eq : Q X Y s = 0 := by simp [Q, total, e.same]
  have same : exp (-(4 * (T-s))) * W s M T = W s M s := by
    unfold W
    rw [mul_left_comm, ← exp_add]
    simp
  have pos : 0 ≤ 1 - exp (-(4 * (T-s))) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  unfold Z drift
  linarith only [eq, same, (abs_le.mp (D.last st)).2, mul_le_mul_of_nonneg_left bound pos]

/-- Convert back to the free output, keeping the signs of both errors. -/
theorem convertFree (e : Envelope a b s T M X Y) (ht : t ∈ Icc s T)
    {E B : ℝ} (endpt : W s M T ≤ E) (bound : R X Y s M t ≤ B) :
    |X t 1 - Y t 1| ≤ max (9/7 * E) (8/21 * E + B) := by
  have low := e.zNonneg t ht
  have high := (abs_le.mp (e.fits t ht)).2
  have pos := e.rNonneg t ht
  have wt := (wMono s e.nonneg ht.2).trans endpt
  unfold Z at low
  unfold R at bound pos
  rw [free_gap]
  exact abs_le.mpr ⟨by linarith only [low, bound, wt, le_max_right (9/7*E) (8/21*E+B)],
    by linarith only [high, pos, wt, le_max_left (9/7*E) (8/21*E+B)]⟩

end Envelope

theorem gain_pos (hd : d ∈ Ioc (0 : ℝ) (1/10)) : 0 < gain d :=
  mul_pos (mul_pos (by norm_num) hd.1) (by linarith [hd.2])

theorem Pair.covered (p : Pair a b X Y) (hs : s ∈ Icc 0 a)
    (ht : t ∈ Icc s T) (stop : T ≤ 100) (gap : 0 < retained h) (D : Data X Y s T η h) :
    |X t 1 - Y t 1| ≤ current s T η h := by
  have st := ht.1.trans ht.2
  obtain ⟨M, e, bound⟩ := sampled_envelope p hs st stop gap D
  apply e.convertFree ht bound
  apply Real.le_sqrt_of_sq_le
  have fin : Z X Y s M T ≤ 2*η + 2/3 * budget s T η h := by
    unfold Z
    linarith only [(abs_le.mp (D.last st)).2, bound]
  exact (e.square ht).trans (mul_le_mul (by linarith only [bound])
    ((e.zMono ht (right_mem_Icc.mpr st) ht.2).trans fin)
    (e.zNonneg t ht) (by linarith [e.pos T]))

theorem Pair.retrospective (p : Pair a b X Y) (hs : s ∈ Icc 0 a)
    (ht : t ∈ Icc s T) (stop : T ≤ 100) (gap : 0 < retained h) (D : Data X Y s T η h)
    (hd : d ∈ Ioc (0 : ℝ) (1/10)) (time : t+d ≤ T) :
    |X t 1 - Y t 1| ≤ delayed s T η h d := by
  have st := ht.1.trans ht.2
  obtain ⟨M, e, bound⟩ := sampled_envelope p hs st stop gap D
  apply e.convertFree ht bound
  apply (le_div_iff₀ (gain_pos hd)).mpr
  have td : t ≤ t+d := le_add_of_nonneg_right hd.1.le
  have lower := e.lookahead ht (t+d) ⟨td, time⟩
  rw [add_sub_cancel_left] at lower
  have early := e.zMono (left_mem_Icc.mpr st) ht ht.1
  have late := e.zMono ⟨ht.1.trans td, time⟩ (right_mem_Icc.mpr st) time
  linarith only [lower, early, late, e.zDrift st bound D]

end
end Sampling
