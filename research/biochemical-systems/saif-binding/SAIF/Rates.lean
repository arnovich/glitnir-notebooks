import SAIF.Strip

/-! # Observing free output, total output and the shape of the dip

For the total, combine free and bound concentrations before taking a
range. For the slope, interpolate the two reference slopes and then add
the binding correction and the state error. Independent ranges for the
two large binding terms would give little information about the slope.
-/

namespace SAIF.Tube.Strip
open Set

structure Snapshot (R : Type) where
  state : Row R
  total : R
  velocity : R
  curvature : R

noncomputable def snapshot (L : ℝ) (x : State) : Snapshot ℝ :=
  ⟨x, x 1 + x 4, rate L x 1, rate L x 0 + (1 + x 1) * rate L x 4 -
    (1 + (L-x 4)) * rate L x 1⟩

def Fits (v : Snapshot Ball) (s : Snapshot ℝ) : Prop :=
  (∀ i, (v.state i).Has (s.state i)) ∧ v.total.Has s.total ∧
    v.velocity.Has s.velocity ∧ v.curvature.Has s.curvature

private def sumRange (P Q : Row Jet) (E : Row Ball) : Ball :=
  hull (P 1 + P 4).range (Q 1 + Q 4).range + E 1 + E 4

private def atEnd (L : Ball) (P : Row Jet) : Ball :=
  (P 0 - P 1 - (P 1 * (Jet.const L.cut - P 4) - P 4)).range

private def factor : Ball := ⟨125000000000000000,0,125000000000000000⟩

private def slope (L K : Ball) (P Q : Row Jet) (E v : Row Ball) : Ball :=
  let change := factor * (Q 1-P 1).range * ((K.cut-L.cut)-(Q 4-P 4).range)
  let ref := hull (atEnd L P) (atEnd K Q) + change
  ref + (E 0 - E 1 - (E 1 * free L K P Q - v 1 * E 4 - E 4))

private def curve (v : Row Ball) (a b : Ball) : Ball :=
  let one : Ball := ⟨scale,0,0⟩
  let c : Ball := ⟨Nat.mul 316129 (Nat.mul 147261 10000000),0,0⟩
  let dc := v 0 - v 1 - b - (⟨200000000000000000,0,0⟩ : Ball) * v 4
  c * (totalZ v).inv - v 0 + (one + v 1) * dc - (one + a) * b

def probe (f : Bool) (L K : Ball) (P Q : Row Jet) (a b : Row Ball) : Snapshot Ball :=
  let E := mix (back f) (fun i => both (a i) (b i))
  let v := extent f (positions P Q) a b
  let b₁ := slope L K P Q E v
  ⟨v, sumRange P Q E, b₁, curve v (free L K P Q - E 4) b₁⟩

private theorem atEnd_ok {L : Ball} {P : Row Jet} {p : State} {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hp : ∀ i, Jet.Fits t (P i) (p i)) :
    (atEnd L P).Has (rate L.mid p 1) :=
  (((hp 0).sub (hp 1)).sub (((hp 1).mul ((Jet.fits_const _ L.cut_has).sub (hp 4)) ht).sub
    (hp 4))).range ht

private theorem slope_ok {L K : Ball} {P Q : Row Jet} {E v : Row Ball} {w t : ℝ}
    {x p q : State} (hw : w ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, Jet.Fits t (P i) (p i)) (hq : ∀ i, Jet.Fits t (Q i) (q i))
    (hv : ∀ i, (v i).Has (x i)) (he : ∀ i, (E i).Has (x i - chord w p q i)) :
    (slope L K P Q E v).Has (rate (line w L.mid K.mid) x 1) := by
  have fac : factor.Has (w*(1-w)) := by
    norm_num [factor, Ball.Has, Ball.mid, Ball.rad, scale, abs_le]
    constructor <;> nlinarith [hw.1, hw.2, sq_nonneg (w-1/2)]
  have move := (fac.mul (((hq 1).sub (hp 1)).range ht)).mul
    ((K.cut_has.sub L.cut_has).sub (((hq 4).sub (hp 4)).range ht))
  have ref := (hull_has hw (atEnd_ok (L := L) ht hp) (atEnd_ok (L := K) ht hq)).add move
  have diff := (((he 1).mul (has_free (L := L) (K := K) hw ht hp hq)).sub
    ((hv 1).mul (he 4))).sub (he 4)
  have out := ref.add (((he 0).sub (he 1)).sub diff)
  convert out using 1
  · rfl
  · norm_num [rate, chord, line]
    ring

private theorem curve_ok {L : ℝ} {a b : Ball} {v : Row Ball} {x : State}
    (hv : ∀ i, (v i).Has (x i)) (hp : (totalZ v).pos = true)
    (ha : a.Has (L - x 4)) (hb : b.Has (rate L x 1)) :
    (curve v a b).Has (snapshot L x).curvature := by
  have one : (⟨scale,0,0⟩ : Ball).Has 1 := by norm_num [Ball.scaled_has, scale]
  have c : (⟨Nat.mul 316129 (Nat.mul 147261 10000000),0,0⟩ : Ball).Has
      (alpha*kappa) := by norm_num [Ball.scaled_has, alpha, kappa, scale]
  have fifth : (⟨200000000000000000,0,0⟩ : Ball).Has (1/5) := by
    norm_num [Ball.scaled_has, scale]
  have dc := ((((hv 0).sub (hv 1)).sub hb).sub (fifth.mul (hv 4)))
  have eq : x 0 - x 1 - rate L x 1 - 1/5 * x 4 = rate L x 4 := by norm_num [rate]; ring
  rw [eq] at dc
  have dx := (c.mul ((has_totalZ hv).inv hp)).sub (hv 0)
  rw [← div_eq_mul_inv] at dx
  exact (dx.add ((one.add (hv 1)).mul dc)).sub ((one.add ha).mul hb)

theorem probe_ok {f : Bool} {L K : Ball} {P Q : Row Jet} {a b : Row Ball}
    {w t : ℝ} {x p q : State} (hw : w ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, Jet.Fits t (P i) (p i)) (hq : ∀ i, Jet.Fits t (Q i) (q i))
    (ok : (totalZ (extent f (positions P Q) a b)).pos = true)
    (box : ∀ j, |mix (realFrame f) (x - chord w p q) j| ≤ affine (mids a) (mids b) t j) :
    Fits (probe f L K P Q a b) (snapshot (line w L.mid K.mid) x) := by
  let E := mix (back f) (fun i => both (a i) (b i))
  have he (i : Fin 5) : (E i).Has (x i - chord w p q i) := by
    have H := has_dot (has_back f i) (fun j => has_both ht (box j))
    change (E i).Has (mix (realBack f) (mix (realFrame f) (x - chord w p q)) i) at H
    rw [unmix] at H
    exact H
  have hv := has_extent ht (has_positions hw ht hp hq) box
  have slopeFit := slope_ok (L := L) (K := K) hw ht hp hq hv he
  refine ⟨hv, ?_, slopeFit, curve_ok hv ok ?_ slopeFit⟩
  · have main := hull_has hw (((hp 1).add (hp 4)).range ht) (((hq 1).add (hq 4)).range ht)
    have H := (main.add (he 1)).add (he 4)
    convert H using 1
    · rfl
    · simp only [snapshot, chord, line]
      ring
  · have H := (has_free (L := L) (K := K) hw ht hp hq).sub (he 4)
    rwa [sub_sub_sub_cancel_right] at H

end SAIF.Tube.Strip
