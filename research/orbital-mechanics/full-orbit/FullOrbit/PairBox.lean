import FullOrbit.Circular
import FullOrbit.Partition

/-! The two tests with a pair of angular lags. -/
namespace FullOrbit.Pack
open E
local infixl:70 " /ₙ " => E.div

def lateBound (d : E) := gap d * (1 /ₙ 2 - 59*gap d /ₙ 1000)
def price (d w z : E) := gap d /ₙ 2 + z*(w^3-3*w*w /ₙ 2+1 /ₙ 2)

def convolution (x direction : E) :=
  x*(3 /ₙ 2-kernel x /ₙ 2)-3*sine x /ₙ 2+direction*err*(x+3) /ₙ 2

def ceiling (x : E) := kernel x+err
def benefit (d x : E) := 2*ceiling x*(impulse (d-x)+err)-3*convolution x (-1)
def cross (d u v : E) :=
  2*ceiling u*((impulse (d-u)+err)*ceiling (v-u)+3*convolution (v-u) 1)
def other (d u : E) := 2*ceiling u*convolution (d-u) 1

def tailCost (w z x : E) := (w^3-1)*(impulse (x-z)+err)
def weight (d w z x j tail : E) :=
  j*price d w z + (100-j)*(w^3*(impulse x-err)-tail)

def triple (d u v w z a b num den tu tv : E) : E × E :=
  (weight d w z u b tu * convolution d (-1) * num - 100*price d w z*other d u*den,
   ((weight d w z u a tu + weight d w z v a tv)*(impulse d-err) -
      100*price d w z*(benefit d u+benefit d v))*num - 100*price d w z*cross d u v*den)

end FullOrbit.Pack
