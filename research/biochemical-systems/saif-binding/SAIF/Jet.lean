import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SAIF.Ball

/-! # Enclosing a polynomial and its remainder on a unit interval

Horner form records one interval for each coefficient. The final interval
may also enclose terms of higher order after dividing out the corresponding
power of time. Multiplication folds those terms into this last interval.
-/

namespace SAIF
open Set

/-- A constant interval or a constant term followed by a shorter expansion. -/
def Pack : ℕ → Type
  | 0 => Ball
  | n + 1 => Ball × Pack n

namespace Pack

/-- A choice of real coefficients in the indicated intervals gives the value
at time `t`. The choices may vary with time. -/
def Fits (t : ℝ) : {n : ℕ} → Pack n → ℝ → Prop
  | 0, p, x => Ball.Has p x
  | _ + 1, p, x => ∃ a b : ℝ, p.1.Has a ∧ Fits t p.2 b ∧ x = a + t * b

private def unit : Ball := ⟨scale / 2, 0, scale / 2⟩

private theorem unit_has {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : unit.Has t := by
  norm_num [unit, Ball.Has, Ball.mid, Ball.rad, scale, abs_le]
  constructor <;> linarith [ht.1, ht.2]

def add : {n : ℕ} → Pack n → Pack n → Pack n
  | 0, p, q => @Add.add Ball _ p q
  | _ + 1, p, q => (p.1 + q.1, add p.2 q.2)

def sub : {n : ℕ} → Pack n → Pack n → Pack n
  | 0, p, q => @Sub.sub Ball _ p q
  | _ + 1, p, q => (p.1 - q.1, sub p.2 q.2)

def smul (a : Ball) : {n : ℕ} → Pack n → Pack n
  | 0, p => @Mul.mul Ball _ a p
  | _ + 1, p => (a * p.1, smul a p.2)

/-- Enclose the last two terms by a single interval. -/
def lower : {n : ℕ} → Pack (n + 1) → Pack n
  | 0, p => p.1 + @Mul.mul Ball _ unit p.2
  | _ + 1, p => (p.1, lower p.2)

/-- Keep all coefficients through degree `n - 1` separate during multiplication.
Only the last interval folds in the remaining powers of `t`. -/
def mul : {n : ℕ} → Pack n → Pack n → Pack n
  | 0, p, q => @Mul.mul Ball _ p q
  | _ + 1, p, q => (p.1 * q.1, add (smul p.1 q.2) (mul p.2 (lower q)))

def range : {n : ℕ} → Pack n → Ball
  | 0, p => p
  | _ + 1, p => p.1 + unit * range p.2

variable {n : ℕ} {p q : Pack n} {t x y : ℝ}

theorem Fits.add (hp : Fits t p x) (hq : Fits t q y) : Fits t (add p q) (x + y) := by
  induction n generalizing x y with
  | zero => exact Ball.Has.add hp hq
  | succ n ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hp
    obtain ⟨c, d, hc, hd, rfl⟩ := hq
    exact ⟨_, _, ha.add hc, ih hb hd, by ring⟩

theorem Fits.sub (hp : Fits t p x) (hq : Fits t q y) : Fits t (sub p q) (x - y) := by
  induction n generalizing x y with
  | zero => exact Ball.Has.sub hp hq
  | succ n ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hp
    obtain ⟨c, d, hc, hd, rfl⟩ := hq
    exact ⟨_, _, ha.sub hc, ih hb hd, by ring⟩

theorem fits_smul {a : Ball} (ha : a.Has x) (hp : Fits t p y) :
    Fits t (smul a p) (x * y) := by
  induction n generalizing y with
  | zero => exact Ball.Has.mul ha hp
  | succ n ih =>
    obtain ⟨b, c, hb, hc, rfl⟩ := hp
    exact ⟨_, _, ha.mul hb, ih hc, by ring⟩

theorem Fits.lower {p : Pack (n + 1)} (hp : Fits t p x) (ht : t ∈ Icc 0 1) :
    Fits t (lower p) x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hp
    exact ha.add ((unit_has ht).mul hb)
  | succ n ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hp
    exact ⟨_, _, ha, ih hb, rfl⟩

theorem Fits.mul (hp : Fits t p x) (hq : Fits t q y) (ht : t ∈ Icc 0 1) :
    Fits t (mul p q) (x * y) := by
  induction n generalizing x y with
  | zero => exact Ball.Has.mul hp hq
  | succ n ih =>
    have short := hq.lower ht
    obtain ⟨a, b, ha, hb, rfl⟩ := hp
    obtain ⟨c, d, hc, hd, rfl⟩ := hq
    exact ⟨_, _, ha.mul hc, (fits_smul ha hd).add (ih hb short), by ring⟩

theorem Fits.range (hp : Fits t p x) (ht : t ∈ Icc 0 1) : (range p).Has x := by
  induction n generalizing x with
  | zero => exact hp
  | succ n ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hp
    exact ha.add ((unit_has ht).mul (ih hb))

end Pack

/-- Five powers of normalized time and a constant term. -/
structure Jet where
  coeffs : Pack 5

namespace Jet

def Fits (t : ℝ) (p : Jet) (x : ℝ) : Prop := Pack.Fits t p.coeffs x

/-- Coefficients in order of increasing powers. -/
def of (a b c d e f : Ball) : Jet := ⟨(a, b, c, d, e, f)⟩

theorem fits_of {a b c d e f : Ball} {A B C D E F : ℝ} (t : ℝ)
    (ha : a.Has A) (hb : b.Has B) (hc : c.Has C) (hd : d.Has D)
    (he : e.Has E) (hf : f.Has F) :
    Fits t (of a b c d e f) (A + t * (B + t * (C + t * (D + t * (E + t * F))))) :=
  ⟨_, _, ha, ⟨_, _, hb, ⟨_, _, hc, ⟨_, _, hd, ⟨_, _, he, hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private def nil : Ball := ⟨0, 0, 0⟩

def const (a : Ball) : Jet := of a nil nil nil nil nil

theorem fits_const {a : Ball} {x : ℝ} (t : ℝ) (ha : a.Has x) : Fits t (const a) x := by
  have h : nil.Has 0 := by norm_num [nil, Ball.Has, Ball.mid, Ball.rad]
  simpa only [const, add_zero, mul_zero] using fits_of t ha h h h h h

def add (p q : Jet) : Jet := ⟨Pack.add p.coeffs q.coeffs⟩
def sub (p q : Jet) : Jet := ⟨Pack.sub p.coeffs q.coeffs⟩
def smul (a : Ball) (p : Jet) : Jet := ⟨Pack.smul a p.coeffs⟩
def mul (p q : Jet) : Jet := ⟨Pack.mul p.coeffs q.coeffs⟩
def range (p : Jet) : Ball := Pack.range p.coeffs

instance : Add Jet := ⟨add⟩
instance : Sub Jet := ⟨sub⟩
instance : Mul Jet := ⟨mul⟩

variable {p q : Jet} {t x y : ℝ}

theorem Fits.add (hp : Fits t p x) (hq : Fits t q y) : Fits t (p + q) (x + y) :=
  Pack.Fits.add hp hq

theorem Fits.sub (hp : Fits t p x) (hq : Fits t q y) : Fits t (p - q) (x - y) :=
  Pack.Fits.sub hp hq

theorem fits_smul {a : Ball} (ha : a.Has x) (hp : Fits t p y) :
    Fits t (smul a p) (x * y) :=
  Pack.fits_smul ha hp

theorem Fits.mul (hp : Fits t p x) (hq : Fits t q y) (ht : t ∈ Icc 0 1) :
    Fits t (p * q) (x * y) :=
  Pack.Fits.mul hp hq ht

theorem Fits.range (hp : Fits t p x) (ht : t ∈ Icc 0 1) : p.range.Has x :=
  Pack.Fits.range hp ht

end Jet
end SAIF
