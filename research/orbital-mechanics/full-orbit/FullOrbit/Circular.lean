import FullOrbit.Expr

/-! Integer expressions used to check the two scalar inequalities. -/
namespace FullOrbit.Pack
open E

local infixl:70 " /ₙ " => E.div

def sine (t : E) : E :=
  let x := t - 31416 /ₙ 10000
  let y := x^2
  x * (-1 + y * (1 /ₙ 6 + y * (-1 /ₙ 120 + y * (1 /ₙ 5040 + y * (-1 /ₙ 362880 + y * (1 /ₙ 39916800))))))

def kernel (t : E) : E :=
  let x := t - 31416 /ₙ 10000
  let y := x^2
  2 + y * (-1 /ₙ 2 + y * (1 /ₙ 24 + y * (-1 /ₙ 720 + y * (1 /ₙ 40320 +
    y * (-1 /ₙ 3628800 + y * (1 /ₙ 479001600))))))

def impulse (t : E) : E := t - sine t
def err : E := 1 /ₙ 2000
def gap (d : E) : E := 6284 /ₙ 1000 - d
def upper (u l : E) := u * (kernel l + err) - sine l + err
def lowerP (u d : E) := u * (kernel d - err) - sine d - err
def lowerQ (u d : E) :=
  2*u*(u*(impulse d-err)-kernel d-err) - (2+gap d /ₙ 2)*gap d
def cut (l : E) := 1 /ₙ 2 + 5*l*l /ₙ 98
def floorNum (l : E) := l - 47 * cut l  /ₙ  50
def cost (d : E) := 27 * gap d + 52
def budget (l z : E) := 250 * (impulse l - err) - z
def blended (d l z a : E) := cost d + a*(budget l z - cost d)
def tail (l : E) := 196 * (impulse (l-1) + err)
def lastNum (d l : E) := l - gap d * cut l  /ₙ  2
def lastCoef (d : E) := 114 /ₙ 100 - gap d ^ 3  /ₙ  12 - 9 * gap d  /ₙ  50

def early (d l u r den : E) : E × E :=
  (lowerP u d * r - 2*upper u l*(kernel (d-l)+err)*den,
   lowerQ u d * r - 4*u*upper u l*(impulse (d-l)+err)*den)

def middle (d l u a b z : E) : E × E :=
  (lowerP u d * blended d l z a * floorNum l -
    2*upper u l*(kernel (d-l)+err)*cost d*l,
   lowerQ u d * blended d l z b * floorNum l -
    4*u*upper u l*(impulse (d-l)+err)*cost d*l)

def late (d l : E) : E × E :=
  (lastNum d l * (impulse l-err) - upper (gap d /ₙ 2) l*(kernel (d-l)+err)*l,
   lastCoef d * (lastNum d l * (impulse l-err)) -
    upper (gap d /ₙ 2) l*(impulse (d-l)+err)*l)

end FullOrbit.Pack
