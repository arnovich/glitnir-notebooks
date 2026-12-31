import SAIF.Coordinates
import SAIF.Curve

/-! # Choosing a reference path

A fourth-order Runge–Kutta recurrence chooses knots. At each knot we use the
rate and its directional derivative to choose a quintic. Only the midpoints
matter for these choices. The subsequent differential inequalities check
the entire polynomial directly, without any accuracy assumption on the
recurrence or its rounding.
-/

namespace SAIF.Tube

private def grid (m n : ℕ) : Ball := ⟨Nat.div (Nat.mul m scale) n, 0, 0⟩

private def halfSat : Ball := grid 147261 1000000
private def supply : Ball := grid (316129 * 147261) (100000 * 1000000)
private def leak : Ball := grid 3 100

private def speed (L : Ball) (x : Row Ball) : Row Ball :=
  let v := (halfSat + x 3).cut.inv
  let binding := x 1 * (L - x 4)
  ![supply * v - x 0,
    x 0 - x 1 - (binding - x 4),
    grid 2 1 - x 1 - leak * x 2,
    x 1 - grid 8 1 * (x 2 + x 3) * x 3 - leak * x 3,
    binding - grid 6 5 * x 4]

/-- The directional derivative of the rate in direction u, on the same grid. -/
private def acceleration (L : Ball) (x u : Row Ball) : Row Ball :=
  let v := (halfSat + x 3).cut.inv
  let binding := u 1 * (L - x 4) - x 1 * u 4
  let pairing := (u 2 + u 3) * x 3 + (x 2 + x 3) * u 3
  ![-(supply * v * v * u 3) - u 0,
    u 0 - u 1 - (binding - u 4),
    -u 1 - leak * u 2,
    u 1 - grid 8 1 * pairing - leak * u 3,
    binding - grid 6 5 * u 4]

private def shift (x : Row Ball) (s : Ball) (u : Row Ball) : Row Ball :=
  fun i => (x i + s * u i).cut

private def portion (s : Ball) (n : ℕ) : Ball :=
  ⟨Nat.div s.p n, Nat.div s.n n, 0⟩

private def rk4 (L s : Ball) (x : Row Ball) : Row Ball :=
  let half := portion s 2
  let a := speed L x
  let b := speed L (shift x half a)
  let c := speed L (shift x half b)
  let d := speed L (shift x s c)
  shift x (portion s 6) (fun i => a i + grid 2 1 * (b i + c i) + d i)

private def steps (L s : Ball) : ℕ → Row Ball → Row Ball
  | 0, x => x
  | n + 1, x => steps L s n (rk4 L s x)

/-- Use n equal substeps for a moving arc. A static arc takes no steps. -/
def advance (L h : Ball) (n : ℕ) (x : Row Ball) : Row Ball :=
  match n with
  | 0 => x
  | k + 1 => steps L (portion h (k + 1)) (k + 1) x

private def tangents (L h : Ball) (moving : Bool) (x : Row Ball) : Row Ball × Row Ball :=
  if moving then
    let u := speed L x
    let w := acceleration L x u
    let factor := h * h * grid 1 2
    (fun i => (h * u i).cut, fun i => (factor * w i).cut)
  else
    (fun _ => grid 0 1, fun _ => grid 0 1)

/-- Both endpoints are stored verbatim. Slopes and half-accelerations use
the normalized clock, hence factors h and h²/2. -/
def arcs (L h : Ball) (moving : Bool) (x y : Row Ball) : Row Quintic.Arc :=
  let left := tangents L h moving x
  let right := tangents L h moving y
  fun i => ⟨x i, left.1 i, left.2 i, y i, right.1 i, right.2 i⟩

theorem arcs_start (L h : Ball) (moving : Bool) (x y : Row Ball) (i : Fin 5) :
    (arcs L h moving x y i).value 0 = (x i).mid :=
  (arcs L h moving x y i).zero

theorem arcs_end (L h : Ball) (moving : Bool) (x y : Row Ball) (i : Fin 5) :
    (arcs L h moving x y i).value 1 = (y i).mid :=
  (arcs L h moving x y i).one

end SAIF.Tube
