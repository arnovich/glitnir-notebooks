import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import SAIF.Model

/-! # A quintic on the unit interval

The endpoint data are the value, slope and half the second derivative at
each end, all in normalized time. The coefficient formulas use only addition,
subtraction and multiplication, so the same expressions work for bounds.
-/

namespace SAIF.Quintic

def cubic {α : Type} [Add α] [Sub α] [Mul α] (three four six ten : α)
    (a b c A B C : α) : α :=
  ten * (A - a) - six * b - four * B - three * c + C

def quartic {α : Type} [Add α] [Sub α] [Mul α] (two three seven eight fifteen : α)
    (a b c A B C : α) : α :=
  eight * b + seven * B + three * c - two * C - fifteen * (A - a)

def quintic {α : Type} [Add α] [Sub α] [Mul α] (three six : α)
    (a b c A B C : α) : α :=
  six * (A - a) - three * (b + B) - c + C

noncomputable section

def val (a b c A B C t : ℝ) : ℝ :=
  let d := cubic 3 4 6 10 a b c A B C
  let e := quartic 2 3 7 8 15 a b c A B C
  let f := quintic 3 6 a b c A B C
  a + t * (b + t * (c + t * (d + t * (e + t * f))))

def vel (a b c A B C t : ℝ) : ℝ :=
  let d := cubic 3 4 6 10 a b c A B C
  let e := quartic 2 3 7 8 15 a b c A B C
  let f := quintic 3 6 a b c A B C
  b + t * (2 * c + t * (3 * d + t * (4 * e + t * (5 * f))))

theorem start (a b c A B C : ℝ) : val a b c A B C 0 = a := by
  simp [val]

theorem finish (a b c A B C : ℝ) : val a b c A B C 1 = A := by
  unfold val cubic quartic quintic
  ring

private theorem horner (a b c d e f t : ℝ) :
    HasDerivAt (fun s => a + s * (b + s * (c + s * (d + s * (e + s * f)))))
      (b + t * (2 * c + t * (3 * d + t * (4 * e + t * (5 * f))))) t := by
  have ht := hasDerivAt_id' t
  have he := (ht.mul_const f).const_add e
  have hd := (ht.mul he).const_add d
  have hc := (ht.mul hd).const_add c
  have hb := (ht.mul hc).const_add b
  convert (ht.mul hb).const_add a using 1
  simp only [Pi.mul_apply]
  ring

theorem deriv (a b c A B C t : ℝ) :
    HasDerivAt (val a b c A B C) (vel a b c A B C t) t :=
  horner a b c (cubic 3 4 6 10 a b c A B C) (quartic 2 3 7 8 15 a b c A B C)
    (quintic 3 6 a b c A B C) t

end

end SAIF.Quintic
