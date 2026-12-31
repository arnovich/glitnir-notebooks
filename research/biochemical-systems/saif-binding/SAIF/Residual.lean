import SAIF.Coordinates
import SAIF.Jet

/-! # Residuals along a polynomial arc

The position jet and its derivative use the same normalized clock. Subtract
the derivative before taking an interval range so that matching coefficients
cancel. In the first equation this requires first clearing the positive
denominator of the supply function.
-/

namespace SAIF.Tube
open Set

/-- Each constant used below is an exact multiple of the grid spacing. -/
private def grid (m n : ℕ) : Ball := ⟨m * scale / n, 0, 0⟩

private def halfSat : Ball := grid 147261 1000000
private def supply : Ball := grid (316129 * 147261) (100000 * 1000000)
private def leak : Ball := grid 3 100

private theorem has_halfSat : halfSat.Has kappa := by
  norm_num [Ball.scaled_has, halfSat, grid, scale, kappa]

private theorem has_supply : supply.Has (alpha * kappa) := by
  norm_num [Ball.scaled_has, supply, grid, scale, alpha, kappa]

private theorem has_leak : leak.Has (3 / 100) := by
  norm_num [Ball.scaled_has, leak, grid, scale]

def denom (P : Row Jet) : Ball := halfSat + (P 3).range

theorem has_denom {P : Row Jet} {p : State} (hp : ∀ i, (P i).range.Has (p i)) :
    (denom P).Has (kappa + p 3) :=
  has_halfSat.add (hp 3)

private def residual (h : Ball) (f w : Jet) : Ball := (Jet.smul h.cut f - w).range

/-- Enclose the error in all five equations over the entire unit interval. -/
def defect (L h : Ball) (P V : Row Jet) : Row Ball :=
  let numerator := Jet.const (h.cut * supply) -
    (Jet.const halfSat + P 3) * (Jet.smul h.cut (P 0) + V 0)
  let binding := P 1 * (Jet.const L.cut - P 4)
  let pairing := Jet.smul (grid 8 1) (P 2 + P 3) * P 3
  ![numerator.range * (denom P).inv,
    residual h (P 0 - P 1 - (binding - P 4)) (V 1),
    residual h (Jet.const (grid 2 1) - P 1 - Jet.smul leak (P 2)) (V 2),
    residual h (P 1 - pairing - Jet.smul leak (P 3)) (V 3),
    residual h (binding - Jet.smul (grid 6 5) (P 4)) (V 4)]

private theorem has_residual {h : Ball} {f w : Jet} {t x y : ℝ}
    (ht : t ∈ Icc 0 1) (hf : Jet.Fits t f x) (hw : Jet.Fits t w y) :
    (residual h f w).Has (h.mid * x - y) :=
  ((Jet.fits_smul h.cut_has hf).sub hw).range ht

private theorem divide_back {d : ℝ} (hd : d ≠ 0) (h a x v : ℝ) :
    (h * a - d * (h * x + v)) * d⁻¹ = h * (a / d - x) - v := by
  rw [sub_mul, mul_comm d, mul_inv_cancel_right₀ hd, div_eq_mul_inv]
  ring

theorem has_defect {L h : Ball} {P V : Row Jet} {p v : State} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hp : ∀ i, Jet.Fits t (P i) (p i))
    (hv : ∀ i, Jet.Fits t (V i) (v i)) (ok : (denom P).pos = true) (i : Fin 5) :
    (defect L h P V i).Has (h.mid * rate L.mid p i - v i) := by
  have two : (grid 2 1).Has 2 := by norm_num [Ball.scaled_has, grid, scale]
  have eight : (grid 8 1).Has 8 := by norm_num [Ball.scaled_has, grid, scale]
  have loss : (grid 6 5).Has (6 / 5) := by norm_num [Ball.scaled_has, grid, scale]
  have binding := (hp 1).mul ((Jet.fits_const t L.cut_has).sub (hp 4)) ht
  fin_cases i
  · have hd := has_denom (P := P) (p := p) (fun j => (hp j).range ht)
    have numerator := (Jet.fits_const t (h.cut_has.mul has_supply)).sub
      (((Jet.fits_const t has_halfSat).add (hp 3)).mul
        ((Jet.fits_smul h.cut_has (hp 0)).add (hv 0)) ht)
    have first := (numerator.range ht).mul (hd.inv ok)
    rw [divide_back (hd.pos ok).ne'] at first
    exact first
  · exact has_residual ht (((hp 0).sub (hp 1)).sub (binding.sub (hp 4))) (hv 1)
  · exact has_residual ht (((Jet.fits_const t two).sub (hp 1)).sub
      (Jet.fits_smul has_leak (hp 2))) (hv 2)
  · have pairing := (Jet.fits_smul eight ((hp 2).add (hp 3))).mul (hp 3) ht
    exact has_residual ht (((hp 1).sub pairing).sub (Jet.fits_smul has_leak (hp 3))) (hv 3)
  · exact has_residual ht (binding.sub (Jet.fits_smul loss (hp 4))) (hv 4)

end SAIF.Tube
