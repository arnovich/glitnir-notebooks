import FullOrbit.LambdaBudget

/-! Transfer from the polynomial inequalities to the exact lag weights. -/

noncomputable section
namespace FullOrbit.Table
open Set Real MeasureTheory FilterGoals
open Lambda hiding upper lower

variable {L d l u a x : ℝ} {X Y : Arc L}

def basic (d : ℝ) := (2+deficit d/2)*deficit d

lemma bridge {f g P B C U Y k r c y N W : ℝ}
    (hf : 0 < f) (hg : 0 ≤ g) (hk : 0 < k)
    (hc : 0 < c) (hy : 0 < y)
    (hu : f ≤ U) (hu' : g ≤ Y) (hp : P ≤ k*W)
    (hB : 0 ≤ B) (hb : B ≤ c*N)
    (hC : 0 ≤ C) (hr : C ≤ y*r)
    (test : 0 < P*B*C - 2*k*U*Y*c*y) :
    2*f*g < W*r*N := by
  have lp : 0 < P := by
    by_contra! h
    have := hf.trans_le hu
    have := hg.trans hu'
    exact test.not_ge (sub_nonpos.mpr
      (le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h hB) hC) (by positivity)))
  have hfu := hf.trans_le hu

  have cmp : 2*k*f*g*c*y ≤ 2*k*U*Y*c*y := by gcongr
  have cmp' : P*B*C ≤ k*W*(c*N)*(y*r) := by
    have := hB.trans hb
    have := hC.trans hr
    have := lp.trans_le hp
    exact mul_le_mul (mul_le_mul hp hb hB (by positivity)) hr hC
      (mul_nonneg (by positivity) (hB.trans hb))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ k*c*y by positivity)
  linarith only [cmp,cmp',test]

lemma allowed (hd : d < 2*π) : d ≤ 6284/1000 := by linarith [pi_lt_d4]

lemma lag_nn (h : 0 ≤ x) : 0 ≤ lag x := sub_nonneg.mpr (Real.sin_le h)

lemma upper_wave (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ)) (hu : 0 < u) :
    wave u x ≤ upper u x := by
  unfold wave ker upper
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (E.ker_error x hx)).2 hu.le,
    (abs_le.mp (E.sin_error x hx)).1]

lemma lower_wave (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ)) (hu : 0 < u) :
    lowerP u x ≤ wave u x := by
  unfold wave ker lowerP
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (E.ker_error x hx)).1 hu.le,
    (abs_le.mp (E.sin_error x hx)).2]

lemma ker_ub (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ)) :
    ker x ≤ kernel x + err := by
  unfold ker
  linarith only [(abs_le.mp (E.ker_error x hx)).2]

lemma lag_ub (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ)) :
    lag x ≤ impulse x + err := by
  unfold lag impulse
  linarith only [(abs_le.mp (E.sin_error x hx)).1]

lemma lag_lb (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ)) :
    impulse x - err ≤ lag x := by
  unfold lag impulse
  linarith only [(abs_le.mp (E.sin_error x hx)).2]

lemma lag_error (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ)) :
    lag x - 2*err ≤ impulse x - err := by
  linarith only [lag_ub E hx]

lemma margin_lb (E : Taylor) (hd : d < 2*π) (h₀ : 0 ≤ d) (hu : 0 < u) :
    lowerQ u d ≤ 2*u*margin u (basic d) d := by
  have e : d ∈ Icc (0:ℝ) (6284/1000) := ⟨h₀,allowed hd⟩
  have hc : basic d ≤ (2+gap d/2)*gap d := by
    have := deficit_pos hd
    unfold basic
    have hdg := gap_pos hd
    have dd := deficit_le d
    gcongr
  have loss_le : 2*u*loss u ≤ 1 := by
    have eq := sq_sqrt (show (0:ℝ) ≤ 1+u^2 by positivity)
    unfold loss
    nlinarith [sq_nonneg (√(1+u^2)-u)]
  have bp : 0 ≤ basic d := by
    have := deficit_pos hd
    unfold basic
    positivity
  have he := sub_le_sub (mul_le_mul_of_nonneg_left (lag_lb E e) hu.le) (ker_ub E e)
  unfold lowerQ margin
  unfold lag at he
  unfold area
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*u by positivity),
    mul_le_mul_of_nonneg_right loss_le bp,hc]

end FullOrbit.Table
