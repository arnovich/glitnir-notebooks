import SAIF.LocalTest

/-! # A continuum of capacities from two reference curves

On a closed interval of capacities, use an affine combination of two
reference polynomials. Interpolation does not generally commute with the
field. The three nonzero corrections below are quadratic in the differences
between endpoints. One is for supply, one for binding, one for annihilation.
The identity is exact, with no small-perturbation assumption.
-/

namespace SAIF.Tube.Strip
open Set

noncomputable def line (w a b : ℝ) : ℝ := (1-w)*a + w*b

noncomputable def chord (w : ℝ) (p q : State) : State :=
  fun i => line w (p i) (q i)

theorem line_self (w a : ℝ) : line w a a = a := by unfold line; ring

theorem dot_chord (w : ℝ) (u p q : State) :
    dot u (chord w p q) = line w (dot u p) (dot u q) := by
  simp only [dot, chord, line]
  ring

private def unit : Ball := ⟨500000000000000000,0,500000000000000000⟩
private def quarter : Ball := ⟨125000000000000000,0,125000000000000000⟩

private theorem unit_has {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) : unit.Has w := by
  norm_num [unit, Ball.Has, Ball.mid, Ball.rad, scale, abs_le]
  constructor <;> linarith [hw.1, hw.2]

private theorem quarter_has {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    quarter.Has (w*(1-w)) := by
  norm_num [quarter, Ball.Has, Ball.mid, Ball.rad, scale, abs_le]
  constructor <;> nlinarith [hw.1, hw.2, sq_nonneg (w-1/2)]

/-- An interval containing each affine combination of a point in either input. -/
def hull (a b : Ball) : Ball :=
  a.cut + unit * (b.cut - a.cut) + ⟨0, 0, Nat.max a.r b.r⟩

theorem hull_has {a b : Ball} {w x y : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    (hx : a.Has x) (hy : b.Has y) : (hull a b).Has (line w x y) := by
  let e : Ball := ⟨0,0,Nat.max a.r b.r⟩
  have ea : a.rad ≤ e.rad := div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.le_max_left a.r b.r) scale_pos.le
  have eb : b.rad ≤ e.rad := div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.le_max_right a.r b.r) scale_pos.le
  have h : e.Has ((1-w)*(x-a.mid) + w*(y-b.mid)) := by
    have hc : e.mid = 0 := by simp [e, Ball.mid]
    rw [Ball.Has, hc, sub_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg (sub_nonneg.mpr hw.2)]
    linarith [mul_le_mul_of_nonneg_left (hx.trans ea) (sub_nonneg.mpr hw.2),
      mul_le_mul_of_nonneg_left (hy.trans eb) hw.1]
  have z := (a.cut_has.add ((unit_has hw).mul (b.cut_has.sub a.cut_has))).add h
  convert z using 1
  · rfl
  unfold line
  ring

def positions (P Q : Row Jet) : Row Jet := fun i =>
  Jet.const (hull (P i).range (Q i).range)

def free (L K : Ball) (P Q : Row Jet) : Ball :=
  hull (L.cut - (P 4).range) (K.cut - (Q 4).range)

theorem has_positions {P Q : Row Jet} {p q : State} {w t : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, Jet.Fits t (P i) (p i)) (hq : ∀ i, Jet.Fits t (Q i) (q i)) (i : Fin 5) :
    Jet.Fits t (positions P Q i) (chord w p q i) :=
  Jet.fits_const _ (hull_has hw ((hp i).range ht) ((hq i).range ht))

theorem has_free {L K : Ball} {P Q : Row Jet} {p q : State} {w t : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, Jet.Fits t (P i) (p i)) (hq : ∀ i, Jet.Fits t (Q i) (q i)) :
    (free L K P Q).Has (line w L.mid K.mid - chord w p q 4) := by
  have z := hull_has hw (L.cut_has.sub ((hp 4).range ht))
    (K.cut_has.sub ((hq 4).range ht))
  convert z using 1
  · rfl
  unfold chord line
  ring

private theorem inverse_gap (w x y : ℝ) (hx : 0 < kappa+x) (hy : 0 < kappa+y)
    (hz : 0 < kappa+line w x y) :
    alpha*kappa/(kappa+line w x y) =
      line w (alpha*kappa/(kappa+x)) (alpha*kappa/(kappa+y)) -
        w*(1-w)*(alpha*kappa*(y-x)*(y-x)*(kappa+x)⁻¹*(kappa+y)⁻¹*
          (kappa+line w x y)⁻¹) := by
  unfold line at hz ⊢
  field_simp
  ring

noncomputable def bend (L K : ℝ) (p q : State) (w : ℝ) (u : State) : ℝ :=
  let dz := q 3 - p 3
  let supply := alpha*kappa*dz*dz*(kappa+p 3)⁻¹*(kappa+q 3)⁻¹*(kappa+chord w p q 3)⁻¹
  let bind := (q 1-p 1)*((K-L)-(q 4-p 4))
  let pair := 8*((q 2-p 2)+dz)*dz
  (u 1-u 4)*bind + u 3*pair - u 0*supply

/-- The extra defect of the interpolant after projecting onto a face normal. -/
theorem bend_eq (w L K : ℝ) (p q u : State)
    (hp : 0 < kappa + p 3) (hq : 0 < kappa + q 3)
    (hm : 0 < kappa + chord w p q 3) :
    dot u (rate (line w L K) (chord w p q)) =
    line w (dot u (rate L p)) (dot u (rate K q)) + w*(1-w)*bend L K p q w u := by
  norm_num [dot, rate, chord, bend]
  rw [inverse_gap w (p 3) (q 3) hp hq hm]
  unfold line
  ring


private def correction (L K : Ball) (P Q : Row Jet) (u : Row Ball) : Ball :=
  let dz := (Q 3-P 3).range
  let c : Ball := ⟨Nat.mul 316129 (Nat.mul 147261 10000000),0,0⟩
  let supply := c * dz * dz * (denom P).inv * (denom Q).inv * (denom (positions P Q)).inv
  let bind := (Q 1-P 1).range * ((K.cut-L.cut)-(Q 4-P 4).range)
  let pair := (⟨8000000000000000000,0,0⟩ : Ball) * ((Q 2-P 2).range + dz) * dz
  (u 1-u 4)*bind + u 3*pair - u 0*supply

def allowance (L K h : Ball) (P Q U V : Row Jet) (u : Row Ball) : Ball :=
  let left := dot u (defect L h P U)
  let right := dot u (defect K h Q V)
  (hull left right + h.cut * quarter * correction L K P Q u).mag

theorem allowance_ok {L K h : Ball} {P Q U V : Row Jet} {W : Row Ball}
    {p q u v m : State} {w t : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, Jet.Fits t (P i) (p i)) (hq : ∀ i, Jet.Fits t (Q i) (q i))
    (hu : ∀ i, Jet.Fits t (U i) (u i)) (hv : ∀ i, Jet.Fits t (V i) (v i))
    (hm : ∀ i, (W i).Has (m i)) (dp : (denom P).pos = true)
    (dq : (denom Q).pos = true) (dm : (denom (positions P Q)).pos = true) :
    |dot m ((fun i => h.mid * rate (line w L.mid K.mid) (chord w p q) i) - chord w u v)| ≤
      (allowance L K h P Q U V W).mid := by
  have hc : (⟨Nat.mul 316129 (Nat.mul 147261 10000000),0,0⟩ : Ball).Has
      (alpha*kappa) := by norm_num [Ball.scaled_has, alpha, kappa, scale]
  have eight : (⟨8000000000000000000,0,0⟩ : Ball).Has 8 := by
    norm_num [Ball.scaled_has, scale]
  have pa := has_denom (p := p) (P := P) (fun i => (hp i).range ht)
  have pb := has_denom (p := q) (P := Q) (fun i => (hq i).range ht)
  have pc := has_denom (p := chord w p q) (P := positions P Q)
    (fun i => (has_positions hw ht hp hq i).range ht)
  have sub (j : Fin 5) := ((hq j).sub (hp j)).range ht
  have x := ((((hc.mul (sub 3)).mul (sub 3)).mul (pa.inv dp)).mul (pb.inv dq)).mul
    (pc.inv dm)
  have y := (sub 1).mul ((K.cut_has.sub L.cut_has).sub (sub 4))
  have z := (eight.mul ((sub 2).add (sub 3))).mul (sub 3)
  have corr : (correction L K P Q W).Has (bend L.mid K.mid p q w m) :=
    ((((hm 1).sub (hm 4)).mul y).add ((hm 3).mul z)).sub ((hm 0).mul x)
  have left := has_dot (b := (fun j => h.mid * rate L.mid p j) - u) hm
    (has_defect (L := L) (h := h) ht hp hu dp)
  have right := has_dot (b := (fun j => h.mid * rate K.mid q j) - v) hm
    (has_defect (L := K) (h := h) ht hq hv dq)
  have H := ((hull_has hw left right).add ((h.cut_has.mul (quarter_has hw)).mul corr)).mag
  refine le_trans (le_of_eq ?_) H
  congr 1
  simp only [dot_sub, dot_scale_right, dot_chord, bend_eq w L.mid K.mid p q m
    (pa.pos dp) (pb.pos dq) (pc.pos dm)]
  unfold line
  ring

end SAIF.Tube.Strip
