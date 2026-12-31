import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SAIF.Invariant
import SAIF.Waiting

/-! # A capacity bound without a monotonicity assumption

Suppose the free output remains at least 1.8 for the first 0.56 units.
Two scalar bounds limit the precursor supply over this period. A weighted
sum of precursor, free output and occupied sites then has a nonpositive
derivative. At the final time its state dependence reduces to free output
alone, with an upper bound below 1.8 whenever the capacity is at least 0.36.
Thus some point in the period must have been below the floor.
-/

namespace SAIF
open Set

/-- While free output remains above the floor, the difference of the
controller pools cannot grow faster than the sloping upper bound. -/
private theorem difference_limit {τ L : ℝ} {X : ℝ → State}
    (hs : solves L τ (τ + 0.56) X) (hd : X τ 2 - X τ 3 ≤ 2.458)
    (hy : ∀ t ∈ Icc τ (τ + 0.56), 1.8 ≤ X t 1) :
    ∀ t ∈ Icc τ (τ + 0.56), X t 2 - X t 3 ≤ 2.458 + 0.13 * (t - τ) := by
  have limit := ceiling (a := τ) (b := τ + 0.56) (u := 2.458)
    (f := fun t => X t 2 - X t 3 - 0.13 * (t - τ))
    (d := fun t => field L (X t) 2 - field L (X t) 3 - 0.13 * 1)
    (by simpa using hd)
    (by
      intro t ht
      have h := hasDerivWithinAt_pi.mp (hs t ht)
      exact ((h 2).sub (h 3)).sub (((hasDerivWithinAt_id t _).sub_const τ).const_mul _))
    (by
      intro t ht excess
      change 2 - 8 * X t 2 * X t 3 - 3 / 100 * X t 2 -
        (X t 1 - 8 * X t 2 * X t 3 - 3 / 100 * X t 3) - 0.13 * 1 ≤ 0
      linarith [hy t ht, ht.1])
  exact fun t ht => by linarith [limit t ht]

private theorem sensor_rate {s y z w : ℝ}
    (hs : 0 ≤ s) (hy : 1.8 ≤ y) (hd : w - z ≤ 2.458 + 0.13 * s) (hz : 0 ≤ z)
    (small : z ≤ 0.0884 - 0.0042 * s) :
    -0.0042 ≤ y - 8 * w * z - 3 / 100 * z := by
  have top : w ≤ 2.458 + 0.13 * s + (0.0884 - 0.0042 * s) := by linarith
  have product := mul_le_mul top small hz (by linarith)
  linarith only [hy, small, product, sq_nonneg (s - 41009 / 105672)]

/-- The sensor pool has an affine lower bound over the same interval. -/
private theorem sensor_limit {τ L : ℝ} {X : ℝ → State}
    (hs : solves L τ (τ + 0.56) X)
    (hp : ∀ t ∈ Icc τ (τ + 0.56), physical L (X t))
    (hd : X τ 2 - X τ 3 ≤ 2.458) (hz : 0.0884 ≤ X τ 3)
    (hy : ∀ t ∈ Icc τ (τ + 0.56), 1.8 ≤ X t 1) :
    ∀ t ∈ Icc τ (τ + 0.56), 0.0884 - 0.0042 * (t - τ) ≤ X t 3 := by
  have gap := difference_limit hs hd hy
  have limit := ceiling (a := τ) (b := τ + 0.56) (u := 0)
    (f := fun t => 0.0884 - 0.0042 * (t - τ) - X t 3)
    (d := fun t => -(0.0042 * 1) - field L (X t) 3)
    (by simpa using hz)
    (by
      intro t ht
      have h := hasDerivWithinAt_pi.mp (hs t ht)
      exact ((((hasDerivWithinAt_id t _).sub_const τ).const_mul _).const_sub _).sub (h 3))
    (by
      intro t ht excess
      rw [mul_one]
      exact sub_nonpos.mpr (sensor_rate (sub_nonneg.mpr ht.1) (hy t ht) (gap t ht) (hp t ht 3).1
        (le_of_lt (sub_pos.mp excess))))
  exact fun t ht => sub_nonpos.mp (limit t ht)

private theorem supply_limit {s : ℝ} {p : State} (h : s ∈ Icc (0 : ℝ) 0.56)
    (hz : 0.0884 - 0.0042 * s ≤ p 3) :
    control p ≤ 1.9755 + 0.036 * s := by
  have den : 0 < kappa + p 3 := by unfold kappa; linarith [h.2]
  apply (div_le_iff₀ den).mpr
  unfold alpha kappa
  have prod := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1.9755 + 0.036 * s by linarith [h.1])
  have arc := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  linarith [h.1]

noncomputable section

/-- Discounted free output, adjusted for precursor supply and binding.
At the final time both extra state coefficients vanish. -/
private def potential (L s : ℝ) (p : State) : ℝ :=
  let a := Real.exp (s - 0.56)
  a * (p 1 - (1.9035 + 0.036 * s) + (0.56 - s) * (p 0 - (1.9395 + 0.036 * s)) +
    1.4 * (1 - a ^ 2) * p 4 - 0.72 * L) + 0.84 * a ^ 3 * L

private def slope (L s : ℝ) (p : State) : ℝ :=
  let a := Real.exp (s - 0.56)
  a * ((0.56 - s) * (control p - (1.9755 + 0.036 * s)) -
    (1 - 1.4 * (1 - a ^ 2)) * (p 1 - 1.8) * (L - p 4))

/-- The coefficient of occupancy cancels its linear rate. This leaves
one term for unused supply and one for the free output above the floor. -/
private theorem potential_deriv {L τ t : ℝ} {S : Set ℝ} {X : ℝ → State}
    (h : HasDerivWithinAt X (field L (X t)) S t) :
    HasDerivWithinAt (fun v => potential L (v - τ) (X v))
      (slope L (t - τ) (X t)) S t := by
  have d := hasDerivWithinAt_pi.mp h
  have ds := (hasDerivWithinAt_id t S).sub_const τ
  have da := (ds.sub_const 0.56).exp
  have dv := ds.const_mul (0.036 : ℝ)
  have dy := (d 1).sub (dv.const_add 1.9035)
  have dx := (ds.const_sub 0.56).mul ((d 0).sub (dv.const_add 1.9395))
  have dc := (((da.pow 2).const_sub 1).const_mul 1.4).mul (d 4)
  have dp := (da.mul (((dy.add dx).add dc).sub_const (0.72 * L))).add
    (((da.pow 3).const_mul 0.84).mul_const L)
  convert dp using 1 <;> try rfl
  norm_num [slope, field, flux, id]
  ring

private theorem exp_start :
    Real.exp (-0.56) ∈ Icc (0.5712 : ℝ) 0.5713 := by
  have e := Real.exp_bound (x := -0.56) (by norm_num) (n := 8) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e
  constructor <;> linarith [(abs_le.mp e).1, (abs_le.mp e).2]

private theorem nonpositive_slope {p : State} {L s : ℝ} (h : s ∈ Icc (0 : ℝ) 0.56)
    (hy : 1.8 ≤ p 1) (hc : p 4 ≤ L)
    (hu : control p ≤ 1.9755 + 0.036 * s) :
    slope L s p ≤ 0 := by
  have ha : 0.5712 ≤ Real.exp (s - 0.56) :=
    exp_start.1.trans (Real.exp_le_exp.mpr (by linarith [h.1]))
  have hk : 0 ≤ 1 - 1.4 * (1 - Real.exp (s - 0.56) ^ 2) := by
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2)
      (sub_nonpos.mpr hu)).trans (mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hy))
        (sub_nonneg.mpr hc))))

private theorem endpoint {p q : State} {L : ℝ} (hL : 0.36 ≤ L)
    (hy : p 1 ≤ 1.9294) (hx : p 0 ≤ 1.9281) (hc : p 4 = 0)
    (h : potential L 0.56 q ≤ potential L 0 p) : q 1 < 1.8 := by
  have a := exp_start
  have lo : 0 ≤ Real.exp (-0.56) := (Real.exp_pos _).le
  have up : Real.exp (-0.56) ^ 3 ≤ 0.5713 ^ 3 :=
    pow_le_pow_left₀ lo a.2 3
  have cost : 0.37463 ≤
      0.12 + 0.72 * Real.exp (-0.56) - 0.84 * Real.exp (-0.56) ^ 3 := by
    linarith [a.1]
  have budget := mul_le_mul cost hL (by norm_num) (by linarith)
  have init := mul_le_mul_of_nonneg_left
    (show p 1 - 1.9035 + 0.56 * (p 0 - 1.9395) ≤ 0.019516 by linarith) lo
  simp only [potential, sub_self, zero_sub, Real.exp_zero, hc] at h
  linarith only [h, budget, init, a.2]

end

/-- A load of at least 0.36 forces an excursion below the floor in less
than one time unit. Only the displayed starting bounds and the equations
on this short interval are needed. -/
theorem large_load_from_state {τ L : ℝ} {X : ℝ → State}
    (hL : 0.36 ≤ L) (hs : solves L τ (τ + 0.56) X)
    (hp : ∀ t ∈ Icc τ (τ + 0.56), physical L (X t))
    (hd : X τ 2 - X τ 3 ≤ 2.458) (hy : X τ 1 ≤ 1.9294)
    (hx : X τ 0 ≤ 1.9281) (hz : 0.0884 ≤ X τ 3) (hc : X τ 4 = 0) :
    ∃ t ∈ Icc τ (τ + 0.56), X t 1 < 1.8 := by
  by_contra! stays
  have sensor := sensor_limit hs hp hd hz stays
  have limit := ceiling (a := τ) (b := τ + 0.56)
    (f := fun t => potential L (t - τ) (X t))
    (d := fun t => slope L (t - τ) (X t)) le_rfl
    (fun t ht => potential_deriv (hs t ht))
    (by
      intro t ht _
      have elapsed : t - τ ∈ Icc (0 : ℝ) 0.56 :=
        ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      exact nonpositive_slope elapsed (stays t ht) (hp t ht 4).2
        (supply_limit elapsed (sensor t ht)))
  have ht : τ + 0.56 ∈ Icc τ (τ + 0.56) := ⟨by linarith, le_rfl⟩
  have ends := limit _ ht
  rw [sub_self, add_sub_cancel_left] at ends
  exact (stays _ ht).not_gt (endpoint hL hy hx hc ends)

open Tube

private def waitRange (i : Fin 5) : Ball :=
  waiting.center i + dot (back false i) (fun j => symmetric (waiting.radius j))

private theorem waiting_bounds {p : State} (h : waiting.holds false (coord p)) :
    p 2 - p 3 ≤ 2.458 ∧ p 1 ≤ 1.9294 ∧ p 0 ≤ 1.9281 ∧ 0.0884 ≤ p 3 := by
  have E (i : Fin 5) : (waitRange i).Has (coord p i) := by
    have H := has_dot (has_back false i) (fun j => has_symmetric (h j))
    change Ball.Has _ (mix (realBack false)
      (mix (realFrame false) (coord p - mids waiting.center)) i) at H
    rw [unmix, Pi.sub_apply] at H
    have sum := (has_mid (waiting.center i)).add H
    change Ball.Has (waitRange i) (mids waiting.center i +
      (coord p i - mids waiting.center i)) at sum
    rwa [add_sub_cancel] at sum
  have d : (⟨2458000000000000000,0,0⟩ : Ball).Has 2.458 := by
    norm_num [Ball.scaled_has, scale]
  have y : (⟨1929400000000000000,0,0⟩ : Ball).Has 1.9294 := by
    norm_num [Ball.scaled_has, scale]
  have x : (⟨1928100000000000000,0,0⟩ : Ball).Has 1.9281 := by
    norm_num [Ball.scaled_has, scale]
  have z : (⟨88400000000000000,0,0⟩ : Ball).Has 0.0884 := by
    norm_num [Ball.scaled_has, scale]
  exact ⟨(sub_pos.mp ((d.sub (E 2)).pos (by decide +kernel))).le,
    (sub_pos.mp ((y.sub (E 1)).pos (by decide +kernel))).le,
    (sub_pos.mp ((x.sub (E 0)).pos (by decide +kernel))).le,
    (sub_pos.mp (((E 3).sub z).pos (by decide +kernel))).le⟩

/-- Uniform in the switch time and with no upper bound on the new capacity.
This does not require the solutions to be ordered by capacity. -/
theorem large_load {τ L : ℝ} {X : ℝ → State}
    (hτ : τ ∈ Icc (14 : ℝ) 87) (hL : 0.36 ≤ L) (hX : LoadBounds τ L X) :
    ∃ t ∈ Icc τ (τ + 0.56), X t 1 < 1.8 := by
  obtain ⟨box, hc⟩ := waiting_at hτ hX
  obtain ⟨hd, hy, hx, hz⟩ := waiting_bounds box
  have sub : Icc τ (τ + 0.56) ⊆ Icc τ 100 :=
    Icc_subset_Icc le_rfl (by linarith [hτ.2])
  exact large_load_from_state hL (fun t ht => (hX.run.right t (sub ht)).mono sub)
    (fun t ht => hX.after t (sub ht)) hd hy hx hz hc

end SAIF
