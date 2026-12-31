import Readout.History
import Sampling.Comparison

/-! # A one-sided comparison for the calibrated circuit

Suppose |Q| is bounded by the growing function W. Add fixed fractions
of W to the occupancy difference C and the total difference Q. The
first adjusted difference R stays nonnegative. The second, Z, increases
at a rate at least 0.8 R. This controls how fast a total discrepancy
could disappear before the next reading.
-/

namespace Sampling
open SAIF Readout Set Real Segment
noncomputable section

def W (s M t : ℝ) := M * exp (4 * (t - s))
def R (X Y : ℝ → State) (s M t : ℝ) := C X Y t + 2/7 * W s M t
def Z (X Y : ℝ → State) (s M t : ℝ) := Q X Y t + 2/3 * W s M t

/-- Only the bounds on total levels are input. -/
structure Envelope (a b s T M : ℝ) (X Y : ℝ → State) : Prop extends Pair a b X Y where
  start : s ∈ Icc 0 a
  stop : T ≤ 100
  nonneg : 0 ≤ M
  fits : ∀ t ∈ Icc s T, |Q X Y t| ≤ W s M t

variable {a b s T M : ℝ} {X Y : ℝ → State}

theorem wDiff (s M t : ℝ) (I : Set ℝ) :
    HasDerivWithinAt (W s M) (4 * W s M t) I t := by
  have d := ((((hasDerivWithinAt_id t I).sub_const s).const_mul 4).exp).const_mul M
  rw [show 4 * W s M t = M * (exp (4 * (t - s)) * (4 * 1)) by unfold W; ring]
  exact d

theorem wMono (s : ℝ) (hm : 0 ≤ M) : Monotone (W s M) := by
  intro l r lr
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hm

namespace Envelope

theorem pos (e : Envelope a b s T M X Y) (t : ℝ) : 0 ≤ W s M t :=
  mul_nonneg e.nonneg (exp_pos _).le

theorem sub (e : Envelope a b s T M X Y) : Icc s T ⊆ Icc (0 : ℝ) 100 :=
  Icc_subset_Icc e.start.1 e.stop

theorem same (e : Envelope a b s T M X Y) : X s = Y s := e.sharedStart e.start

/-- The nonnegative source (A−B)y_Y helps the earlier run. The weight
2/7 is valid even when the number of vacant sites reaches two. -/
theorem rSlope (e : Envelope a b s T M X Y) {l r A B t : ℝ}
    (h : Segment X Y l r A B) (ht : t ∈ Icc l r) (time : t ∈ Icc s T) :
    -(decay X Y A t) * R X Y s M t ≤ cRate X Y A B t + 2/7 * (4 * W s M t) := by
  have vac := h.vacancies t ht
  have low := mul_le_mul_of_nonneg_left (abs_le.mp (e.fits t time)).1 vac.1
  have source : 0 ≤ forcing Y A B t :=
    mul_nonneg (sub_nonneg.mpr h.order) (h.py t ht 1).1
  unfold cRate R decay
  linarith only [low, source, mul_le_mul_of_nonneg_right vac.2 (e.pos t),
    mul_nonneg (h.py t ht 1).1 (e.pos t), e.pos t]

theorem rNonneg (e : Envelope a b s T M X Y) :
    ∀ t ∈ Icc s T, 0 ≤ R X Y s M t := by
  have cmp : ∀ t ∈ Icc s T, -R X Y s M t ≤ 0 := by
    refine e.fence (f := fun t => -R X Y s M t) e.start.1 e.stop ?_ ?_
    · unfold R C
      rw [e.same]
      linarith [e.pos s]
    intro l r A B sub h t ht
    refine ⟨_, ((h.occDiff t ht).add ((wDiff s M t _).const_mul (2/7))).neg, ?_⟩
    intro ex
    have d : 0 ≤ decay X Y A t := by
      unfold decay
      linarith [(h.vacancies t ht).1, (h.py t ht 1).1]
    linarith only [e.rSlope h ht (sub ht), mul_nonneg d ex.le]
  exact fun t ht => neg_nonpos.mp (cmp t ht)

theorem input (e : Envelope a b s T M X Y) (t : ℝ) (ht : t ∈ Icc s T) :
    X t 1 - Y t 1 ≤ 9/7 * W s M t := by
  rw [free_gap]
  have low := e.rNonneg t ht
  unfold R at low
  linarith only [(abs_le.mp (e.fits t ht)).2, low]

/-- In the difference of the controller coordinates the pairing term cancels. -/
private theorem controller (e : Envelope a b s T M X Y) :
    ∀ t ∈ Icc s T, X t 3 - X t 2 - (Y t 3 - Y t 2) - 9/28 * W s M t ≤ 0 := by
  refine e.fence (f := fun t => X t 3 - X t 2 - (Y t 3 - Y t 2) - 9/28 * W s M t)
    e.start.1 e.stop ?_ ?_
  · rw [e.same]
    linarith [e.pos s]
  intro l r A B sub h t ht
  refine ⟨_, (((h.coordX t ht 3).sub (h.coordX t ht 2)).sub
    ((h.coordY t ht 3).sub (h.coordY t ht 2))).sub ((wDiff s M t _).const_mul (9/28)), ?_⟩
  intro ex
  simp only [field, Matrix.cons_val]
  linarith only [e.input t (sub ht), ex, e.pos t]

private theorem sensor (e : Envelope a b s T M X Y) :
    ∀ t ∈ Icc s T, X t 3 - Y t 3 - 9/28 * W s M t ≤ 0 := by
  refine e.fence (f := fun t => X t 3 - Y t 3 - 9/28 * W s M t)
    e.start.1 e.stop ?_ ?_
  · rw [e.same]
    linarith [e.pos s]
  intro l r A B sub h t ht
  refine ⟨_, ((h.coordX t ht 3).sub (h.coordY t ht 3)).sub
    ((wDiff s M t _).const_mul (9/28)), ?_⟩
  intro ex
  have more : Y t 2 ≤ X t 2 := by linarith only [ex, e.controller t (sub ht)]
  have high : Y t 3 ≤ X t 3 := by linarith only [ex, e.pos t]
  have prod := mul_le_mul more high (h.py t ht 3).1 (h.px t ht 2).1
  simp only [field, Matrix.cons_val]
  linarith only [e.input t (sub ht), high, prod]

/-- The decreasing supply function has Lipschitz constant below 22. -/
private theorem supply (e : Envelope a b s T M X Y) (t : ℝ) (ht : t ∈ Icc s T) :
    control (Y t) - control (X t) ≤ 22 * (9/28 * W s M t) := by
  have dx := e.hx.denominator t (e.sub ht)
  have dy := e.hy.denominator t (e.sub ht)
  have kx := kappa_pos.trans_le dx
  have ky := kappa_pos.trans_le dy
  have prod := mul_le_mul dy dx kappa_pos.le ky.le
  have bound : alpha * kappa ≤ 22 * (kappa*kappa) := by norm_num [alpha, kappa]
  have size := bound.trans (mul_le_mul_of_nonneg_left prod (by norm_num))
  unfold SAIF.control
  rw [div_sub_div _ _ ky.ne' kx.ne']
  apply (div_le_iff₀ (mul_pos ky kx)).mpr
  linarith only [mul_le_mul_of_nonneg_left (sub_nonpos.mp (e.sensor t ht))
    (mul_pos alpha_pos kappa_pos).le, mul_le_mul_of_nonneg_right size (e.pos t)]

theorem precursor (e : Envelope a b s T M X Y) :
    ∀ t ∈ Icc s T, Y t 0 - X t 0 - 10/7 * W s M t ≤ 0 := by
  refine e.fence (f := fun t => Y t 0 - X t 0 - 10/7 * W s M t)
    e.start.1 e.stop ?_ ?_
  · rw [e.same]
    linarith [e.pos s]
  intro l r A B sub h t ht
  refine ⟨_, ((h.coordY t ht 0).sub (h.coordX t ht 0)).sub
    ((wDiff s M t _).const_mul (10/7)), ?_⟩
  intro ex
  change control (Y t) - Y t 0 - (control (X t) - X t 0) - _ ≤ _
  linarith only [ex, e.supply t (sub ht), e.pos t]

theorem zSlope (e : Envelope a b s T M X Y) (t : ℝ) (ht : t ∈ Icc s T) :
    4/5 * R X Y s M t ≤ qRate X Y t + 2/3 * (4 * W s M t) := by
  unfold R qRate
  linarith only [e.precursor t ht, (abs_le.mp (e.fits t ht)).2, e.pos t]

theorem zMono (e : Envelope a b s T M X Y) : MonotoneOn (Z X Y s M) (Icc s T) := by
  intro u hu v hv uv
  have cmp : ∀ t ∈ Icc u v, Z X Y s M u - Z X Y s M t ≤ 0 := by
    refine e.fence (f := fun t => Z X Y s M u - Z X Y s M t)
      (e.sub hu).1 (e.sub hv).2 (by simp) ?_
    intro l r A B sub h t ht
    have time := Icc_subset_Icc hu.1 hv.2 (sub ht)
    refine ⟨_, ((h.totalDiff t ht).add ((wDiff s M t _).const_mul (2/3))).const_sub _, ?_⟩
    intro _
    linarith only [e.zSlope t time, e.rNonneg t time]
  exact sub_nonpos.mp (cmp v ⟨uv, le_rfl⟩)

theorem zNonneg (e : Envelope a b s T M X Y) (t : ℝ) (ht : t ∈ Icc s T) :
    0 ≤ Z X Y s M t := by
  apply le_trans _ (e.zMono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
  unfold Z Q total
  rw [e.same]
  linarith [e.pos s]

end Envelope
end
end Sampling
