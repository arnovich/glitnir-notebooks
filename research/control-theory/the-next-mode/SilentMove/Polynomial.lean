import SilentMove.Moments

/-! # A trigonometric polynomial with the prescribed switching points

Use a finite sum so the polynomial is defined even at the edge of the
movement window. Multiplying by cos a − cos t makes the sum telescope.
The same identity also measures the cost of nonzero final displacements.
-/
noncomputable section
namespace SilentMove
open Real MeasureTheory

def weight (n : ℕ) (a t : ℝ) :=
  sin (n*a) + ∑ j ∈ Finset.Ico 1 n, 2 * sin (((n:ℝ)-j)*a) * cos (j*t)

private def edge (n : ℕ) (a t : ℝ) (j : ℕ) :=
  sin (((n:ℝ)-j)*a+a) * cos (j*t) - sin (((n:ℝ)-j)*a) * cos (j*t-t)

private theorem cancel (n j : ℕ) (a t : ℝ) :
    (cos a - cos t) * (2 * sin (((n:ℝ)-j)*a) * cos (j*t)) =
      edge n a t j - edge n a t (j+1) := by
  unfold edge
  rw [Nat.cast_succ, show (n-(j+1:ℝ))*a = (n-(j:ℝ))*a-a by ring,
    sub_add_cancel, add_mul,one_mul, add_sub_cancel_right,
    sin_add,sin_sub,cos_add,cos_sub]
  ring

theorem factor {n : ℕ} (hn : 0 < n) (a t : ℝ) :
    (cos a - cos t) * weight n a t = sin a * (cos (n*a) - cos (n*t)) := by
  unfold weight
  rw [mul_add,Finset.mul_sum]
  simp_rw [cancel]
  rw [Finset.sum_Ico_eq_sub _ (show 1 ≤ n from hn),
    Finset.sum_range_sub',Finset.sum_range_sub']
  simp only [edge,Nat.cast_one,one_mul,sub_self,zero_mul,zero_add,sin_zero,cos_zero]
  rw [show (n-1:ℝ)*a = n*a-a by ring,sub_add_cancel,sin_sub]
  ring

theorem continuous_weight (n : ℕ) (a : ℝ) : Continuous (weight n a) := by
  unfold weight
  fun_prop

def leakage (n : ℕ) (a : ℝ) (u : ℝ → ℝ) :=
  ∑ j ∈ Finset.Ico 1 n, 2 * sin (((n:ℝ)-j)*a) * C u j

theorem weighted_integral {u : ℝ → ℝ} (hu : IntegrableSpeed u) (n : ℕ) (a : ℝ) :
    (∫ t in (0:ℝ)..turn, u t * weight n a t) =
      sin (n*a) * distance u + leakage n a u := by
  let f (j : ℕ) (t : ℝ) := 2 * sin (((n:ℝ)-j)*a) * (u t * cos (j*t))
  have hi (j : ℕ) (_ : j ∈ Finset.Ico 1 n) : IntegrableSpeed (f j) :=
    (hu.mul_continuousOn (g := fun t => cos (j*t)) (by fun_prop)).const_mul _
  have hs : IntegrableSpeed (fun t => ∑ j ∈ Finset.Ico 1 n, f j t) := by
    have fe : (fun t => ∑ j ∈ Finset.Ico 1 n, f j t) = ∑ j ∈ Finset.Ico 1 n, f j := by
      ext t; simp only [Finset.sum_apply]
    rw [fe]
    exact IntervalIntegrable.sum (Finset.Ico 1 n) hi
  have he : (fun t => u t * weight n a t) = fun t =>
      sin (n*a) * u t + ∑ j ∈ Finset.Ico 1 n, f j t := by
    funext t
    rw [weight,mul_add,Finset.mul_sum,mul_comm (u t) (sin _)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by unfold f; ring
  rw [he,intervalIntegral.integral_add (hu.const_mul _) hs,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hi]
  simp only [f,intervalIntegral.integral_const_mul,leakage,C,cInt,distance]

theorem silent_leakage {n : ℕ} {u : ℝ → ℝ} (hu : IntegrableSpeed u)
    (h : Quiet n u) (a : ℝ) : leakage n a u = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
  rw [((quiet_iff hu).mp h j hl hr).1,mul_zero]

end SilentMove
