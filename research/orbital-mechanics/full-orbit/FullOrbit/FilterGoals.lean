import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Polynomial interface for the double-zero certificate.
The variables d and l are the prefix length and lag in radians. -/

noncomputable section
namespace FullOrbit.FilterGoals
open Set Real

def sine (t : ℝ) : ℝ :=
  let x := t - 31416/10000
  let y := x^2
  x * (-1 + y * (1/6 + y * (-1/120 + y * (1/5040 + y * (-1/362880 + y * (1/39916800))))))

def kernel (t : ℝ) : ℝ :=
  let x := t - 31416/10000
  let y := x^2
  2 + y * (-1/2 + y * (1/24 + y * (-1/720 + y * (1/40320 +
    y * (-1/3628800 + y * (1/479001600))))))

def impulse (t : ℝ) : ℝ := t - sine t
def err : ℝ := 1/2000
def gap (d : ℝ) : ℝ := 6284/1000 - d
def upper (u l : ℝ) := u * (kernel l + err) - sine l + err
def lowerP (u d : ℝ) := u * (kernel d - err) - sine d - err
def lowerQ (u d : ℝ) :=
  2*u*(u*(impulse d-err)-kernel d-err) - (2+gap d/2)*gap d
def cut (l : ℝ) := 1/2 + 5*l*l/98
def floorNum (l : ℝ) := l - 47 * cut l / 50
def cost (d : ℝ) := 27 * gap d + 52
def budget (l z : ℝ) := 250 * (impulse l - err) - z
def blended (d l z a : ℝ) := cost d + a*(budget l z - cost d)
def tail (l : ℝ) := 196 * (impulse (l-1) + err)
def lastNum (d l : ℝ) := l - gap d * cut l / 2
def lastCoef (d : ℝ) := 114/100 - gap d ^ 3 / 12 - 9 * gap d / 50

def Early (d l u r den : ℝ) : Prop :=
  0 < lowerP u d * r - 2*upper u l*(kernel (d-l)+err)*den ∧
  0 < lowerQ u d * r - 4*u*upper u l*(impulse (d-l)+err)*den

def Middle (d l u a b z : ℝ) : Prop :=
  0 < lowerP u d * blended d l z a * floorNum l -
    2*upper u l*(kernel (d-l)+err)*cost d*l ∧
  0 < lowerQ u d * blended d l z b * floorNum l -
    4*u*upper u l*(impulse (d-l)+err)*cost d*l

def Late (d l : ℝ) : Prop :=
  0 < lastNum d l * (impulse l-err) - upper (gap d/2) l*(kernel (d-l)+err)*l ∧
  0 < lastCoef d * (lastNum d l * (impulse l-err)) -
    upper (gap d/2) l*(impulse (d-l)+err)*l

def EarlyRow (d u : ℝ) : Prop :=
  (∀ l ∈ Icc (0:ℝ) (590/1000), Early d l u 1 (gap d+2)) ∧
  (∀ l ∈ Icc (590/1000:ℝ) d, Early d l u (floorNum l) l)

def MiddleRow (d u a b : ℝ) : Prop :=
  (∀ l ∈ Icc (700/1000:ℝ) 1, Middle d l u a b 0) ∧
  (∀ l ∈ Icc (1:ℝ) d, Middle d l u a b (tail l))

structure Taylor : Prop where
  sin_error : ∀ t ∈ Icc (0:ℝ) (6284/1000), |sin t - sine t| ≤ err
  ker_error : ∀ t ∈ Icc (0:ℝ) (6284/1000), |1 - cos t - kernel t| ≤ err

structure Rows : Prop where
  first : ∀ d ∈ Icc (1400/1000:ℝ) 2, EarlyRow d 10
  second : ∀ d ∈ Icc (2:ℝ) (2700/1000), EarlyRow d 5
  third : ∀ d ∈ Icc (2700/1000:ℝ) 3, EarlyRow d (14/5)
  fourth : ∀ d ∈ Icc (3:ℝ) (3100/1000), MiddleRow d (7*gap d/10) (d-11/4) 0
  fifth : ∀ d ∈ Icc (3100/1000:ℝ) (3750/1000),
    MiddleRow d (7*gap d/10) (d-11/4) (d-31/10)
  sixth : ∀ d ∈ Icc (3750/1000:ℝ) 4, MiddleRow d (7*gap d/10) 1 (d-31/10)
  seventh : ∀ d ∈ Icc (4:ℝ) (5250/1000), MiddleRow d (3*gap d/5) 1 1
  eighth : ∀ d ∈ Icc (5250/1000:ℝ) (6284/1000),
    ∀ l ∈ Icc (1800/1000:ℝ) d, Late d l

end FullOrbit.FilterGoals
