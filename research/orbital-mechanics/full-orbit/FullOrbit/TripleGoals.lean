import FullOrbit.FilterGoals

/-! Polynomial interface for the triple-zero estimates.
The variables d, u, v are the deadline and two ordered lags.
The two weights a and b are percentages. -/

noncomputable section
namespace FullOrbit.TripleGoals
open Set FilterGoals

def lateBound (d : ℝ) := gap d * (1/2 - 59*gap d/1000)
def price (d w z : ℝ) := gap d/2 + z*(w^3-3*w*w/2+1/2)

def convolution (x direction : ℝ) :=
  x*(3/2-kernel x/2)-3*sine x/2+direction*err*(x+3)/2

def ceiling (x : ℝ) := kernel x+err
def benefit (d x : ℝ) := 2*ceiling x*(impulse (d-x)+err)-3*convolution x (-1)
def cross (d u v : ℝ) :=
  2*ceiling u*((impulse (d-u)+err)*ceiling (v-u)+3*convolution (v-u) 1)
def other (d u : ℝ) := 2*ceiling u*convolution (d-u) 1

def tailCost (w z x : ℝ) := (w^3-1)*(impulse (x-z)+err)
def weight (d w z x j tail : ℝ) :=
  j*price d w z + (100-j)*(w^3*(impulse x-err)-tail)

def Tests (d u v w z a b num den tu tv : ℝ) : Prop :=
  0 < weight d w z u b tu * convolution d (-1) * num - 100*price d w z*other d u*den ∧
  0 < ((weight d w z u a tu + weight d w z v a tv)*(impulse d-err) -
      100*price d w z*(benefit d u+benefit d v))*num - 100*price d w z*cross d u v*den

def Row (d w z a r b bound : ℝ) : Prop :=
  ∀ u ∈ Icc 0 d, ∀ v ∈ Icc u d,
    Tests d u v w z a b
      (if u ≤ r then 1 else u-bound*cut u)
      (if u ≤ r then gap d+158/100 else u)
      (if u ≤ z then 0 else tailCost w z u)
      (if v ≤ z then 0 else tailCost w z v)

structure Rows : Prop where
  first : ∀ d ∈ Icc (1400/1000:ℝ) (3000/1000),
    Row d (200/100) (600/1000) 60 (580/1000) 100 (94/100)
  second : ∀ d ∈ Icc (3000/1000:ℝ) (3600/1000),
    Row d (220/100) (550/1000) 60 (610/1000) 100 (94/100)
  third : ∀ d ∈ Icc (3600/1000:ℝ) (3800/1000),
    Row d (220/100) (550/1000) 60 (610/1000) 100 (lateBound d)
  fourth : ∀ d ∈ Icc (3800/1000:ℝ) (4400/1000),
    Row d (220/100) (500/1000) 65 (590/1000) 100 (lateBound d)
  fifth : ∀ d ∈ Icc (4400/1000:ℝ) (4800/1000),
    Row d (210/100) (400/1000) 55 (510/1000) 70 (lateBound d)
  sixth : ∀ d ∈ Icc (4800/1000:ℝ) (5000/1000),
    Row d (190/100) (400/1000) 45 (450/1000) 70 (lateBound d)
  seventh : ∀ d ∈ Icc (5000/1000:ℝ) (5500/1000),
    Row d (180/100) (400/1000) 40 (350/1000) 70 (lateBound d)
  eighth : ∀ d ∈ Icc (5500/1000:ℝ) (5600/1000),
    Row d (165/100) (400/1000) 40 (320/1000) 70 (lateBound d)
  ninth : ∀ d ∈ Icc (5600/1000:ℝ) (5900/1000),
    Row d (150/100) (400/1000) 35 (280/1000) 70 (lateBound d)
  tenth : ∀ d ∈ Icc (5900/1000:ℝ) (6284/1000),
    Row d (135/100) (300/1000) 35 (230/1000) 70 (lateBound d)

end FullOrbit.TripleGoals
