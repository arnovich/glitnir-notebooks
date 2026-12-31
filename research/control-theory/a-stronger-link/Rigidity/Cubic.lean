import Rigidity.Cost

/-! # A test that distinguishes the two ends of the experiment

With perfect proportionality, D = Mx + Ny − H and e = a − mb obey
D' = Γ b² and e' = m D b. The derivative of m D³ − 3Γ D b e
therefore vanishes. The cubic is odd in D, so the two endpoints
forced by equality give different test values whenever P ≠ S. -/
namespace Chain.Rigidity
open Set Assist
noncomputable section

abbrev Vector := Fin 4 → ℝ

def applyRow (r : Vector) (a b p s : ℝ) : ℝ := form (r 0) (r 1) (r 2) (r 3) a b p s

def weight (r : Vector) : ℝ := size (r 0) (r 1) (r 2) (r 3)

theorem row_sq (r : Vector) (a b p s : ℝ) :
    (applyRow r a b p s)^2 ≤ weight r * size a b p s :=
  form_sq _ _ _ _ _ _ _ _

namespace Parameters

variable {g K P S l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes} (q : Parameters g K P S)

def moment (x a b y : ℝ) : ℝ :=
  let D := q.level x y
  q.m*D^3 - 3*q.delta*D*b*(a-q.m*b)

def rowE (x a b y : ℝ) : Vector :=
  let D := q.level x y
  ![-3*q.m*D^2*q.M^2 - 3*q.delta*D*K,
    -3*q.m^2*D^2*q.M^2 - 3*q.delta*D*(q.M*x-2*g-q.m*K),
    3*q.delta*q.M*a*b, -3*q.delta*(q.N*b^2-D*y)]

def rowF (x y : ℝ) : Vector :=
  let D := q.level x y
  ![-3*q.m*D^2*q.M, -3*q.delta*D*x, 0, 0]

def rowH (x y : ℝ) : Vector :=
  let D := q.level x y
  ![0, 3*q.m*D^2*q.N-3*q.delta*D*q.m*y, 0, 0]

def rate (x a b y p s : ℝ) : ℝ :=
  applyRow (q.rowE x a b y) a b p s * (a-q.m*b) +
  applyRow (q.rowF x y) a b p s * (p-q.M*a) +
  applyRow (q.rowH x y) a b p s * (s-q.N*b)

private theorem variation (x a b y p s : ℝ) :
    let D := q.level x y
    let dD := q.M*(-(p*a))+q.N*(s*b)
    let e := a-q.m*b
    let db := K*a-g*b-s*y
    let de := p*x-g*a-K*b-q.m*db
    q.m*(3*D^2*dD) -
      (((3*q.delta*dD)*b+3*q.delta*D*db)*e + 3*q.delta*D*b*de) =
    q.rate x a b y p s := by
  have level_rate : q.M*(-(p*a))+q.N*(s*b) =
      q.delta*b^2-q.M^2*(a+q.m*b)*(a-q.m*b)-q.M*a*(p-q.M*a)+q.N*b*(s-q.N*b) := by
    unfold delta
    ring
  have defect_rate : p*x-g*a-K*b-q.m*(K*a-g*b-s*y) =
      q.m*q.level x y*b+(q.M*x-g-q.m*K)*(a-q.m*b)+x*(p-q.M*a)+q.m*y*(s-q.N*b) := by
    unfold level
    linear_combination b * q.tune
  simp [rate,applyRow,form,rowE,rowF,rowH]
  linear_combination 3*q.m*(q.level x y)^2 * level_rate -
    3*q.delta*(q.level x y)*b * defect_rate

theorem derivative (hz : Motion g K p s l r z) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (fun t => q.moment (z.x t) (z.a t) (z.b t) (z.y t))
      (q.rate (z.x t) (z.a t) (z.b t) (z.y t) (p t) (s t)) (Icc l r) t := by
  have hD := (((hz.input t ht).const_mul q.M).add ((hz.output t ht).const_mul q.N)).sub_const q.H
  have he := (hz.first t ht).sub ((hz.second t ht).const_mul q.m)
  have hc := (((hD.const_mul (3*q.delta)).mul (hz.second t ht)).mul he)
  refine (((hD.pow 3).const_mul q.m).sub hc).congr_deriv ?_
  simpa only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,level] using q.variation (z.x t) (z.a t) (z.b t) (z.y t) (p t) (s t)

end Parameters
end
end Chain.Rigidity
