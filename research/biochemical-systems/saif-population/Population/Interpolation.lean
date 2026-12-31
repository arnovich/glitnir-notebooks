import Mathlib.Topology.Algebra.Polynomial
import Population.Powers

/-! # Small corrections for vanishing odd moments

Use one location x very near zero and n fixed positive radii.
Lagrange interpolation in the squared radius makes the first n odd
moments vanish. The corrections shrink with x. Their signs will be
absorbed by reflecting the corresponding locations.
-/

namespace Population
open Filter Polynomial Set
open scoped Topology
noncomputable section

namespace OddMoments
variable {n : ℕ} {R x : ℝ}

def radius (R : ℝ) (i : Fin n) := R / (i.val+1 : ℝ)
def node (R : ℝ) (i : Fin n) := (radius R i)^2

theorem range (hr : 0 < R) (i : Fin n) : radius R i ∈ Ioc (0 : ℝ) R := by
  unfold radius
  exact ⟨by positivity, div_le_self hr.le (by simp)⟩

theorem distinct (hr : 0 < R) : Function.Injective (node (n := n) R) := by
  intro i j eq
  have pos := add_pos (range hr i).1 (range hr j).1
  unfold node at eq
  have diff : radius R i = radius R j := by
    have mul : (radius R i-radius R j) * (radius R i+radius R j) = 0 := by
      linarith only [eq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_right pos.ne')
  unfold radius at diff
  have h := mul_left_cancel₀ hr.ne' ((div_eq_div_iff (by positivity) (by positivity)).mp diff)
  exact Fin.ext ((Nat.cast_injective (R := ℝ)) (by linarith only [h]))

def basis (R : ℝ) (i : Fin n) :=
  Lagrange.basis Finset.univ (node R) i

def correction (R : ℝ) (i : Fin n) (x : ℝ) :=
  -x * (basis R i).eval (x^2) / radius R i

theorem no_zero (hr : 0 < R) (xp : 0 < x)
    (small : ∀ i : Fin n, x < radius R i) (i : Fin n) : correction R i x ≠ 0 := by
  have polynomial : (basis R i).eval (x^2) ≠ 0 := by
    rw [basis, Lagrange.basis, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have nonzero : node R i - node R j ≠ 0 := sub_ne_zero.mpr
      (fun eq => (Finset.mem_erase.mp hj).1 ((distinct hr eq).symm))
    have less : x^2 < node R j := by
      unfold node
      exact pow_lt_pow_left₀ (small j) xp.le (by decide)
    rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (inv_ne_zero nonzero) (sub_ne_zero.mpr less.ne)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr xp.ne') polynomial) (range hr i).1.ne'

theorem small_tail (n : ℕ) (hr : 0 < R) {ε : ℝ} (ep : 0 < ε) :
    ∃ x ∈ Ioc (0 : ℝ) R, (∀ i : Fin n, correction R i x ≠ 0) ∧
      (∑ i : Fin n, |correction R i x|) < ε/2 := by
  have close : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i : Fin n, x < radius R i :=
    eventually_all.mpr fun i => eventually_lt_nhds (range hr i).1
  have cont : ContinuousAt (fun x => ∑ i : Fin n, |correction R i x|) 0 := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have f : Continuous (correction R i) :=
      (continuous_id.neg.mul ((basis R i).continuous.comp (continuous_id.pow 2))).div_const _
    exact f.abs.continuousAt
  have tiny : ∀ᶠ x in 𝓝 (0 : ℝ), (∑ i : Fin n, |correction R i x|) < ε/2 :=
    cont.eventually_lt continuousAt_const (by simpa [correction] using half_pos ep)
  have inside : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) R := Ioo_mem_nhdsGT hr
  obtain ⟨u, hu, near, cost⟩ :=
    (inside.and ((close.and tiny).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u, ⟨hu.1,hu.2.le⟩, no_zero hr hu.1 near, cost⟩

theorem interpolate (hr : 0 < R) (x : ℝ) (j : ℕ) (lt : j < n) :
    (∑ i : Fin n, (node R i)^j * (basis R i).eval (x^2)) = (x^2)^j := by
  have inj : InjOn (node R) (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    (distinct hr).injOn
  have deg : (X^j : ℝ[X]).degree < ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast lt
  have eq := congrArg (Polynomial.eval (x^2)) (Lagrange.eq_interpolate inj deg)
  simpa only [basis, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X] using eq.symm

def orient (d r : ℝ) := if 0 ≤ d then r else -r

theorem abs_orient {r : ℝ} (d : ℝ) (rn : 0 ≤ r) : |orient d r| = r := by
  unfold orient
  split <;> simp [abs_of_nonneg rn]

theorem signed (d r : ℝ) (j : ℕ) :
    |d| * (orient d r)^(2*j+1) = d * (r^2)^j * r := by
  rw [pow_succ, pow_mul]
  unfold orient
  split
  next h => rw [abs_of_nonneg h]; ring
  next h => rw [abs_of_neg (not_le.mp h), neg_sq]; ring

theorem cancel (hr : 0 < R) (x : ℝ) (j : ℕ) (lt : j < n) :
    x^(2*j+1) + (∑ i : Fin n, |correction R i x| *
      (orient (correction R i x) (radius R i))^(2*j+1)) = 0 := by
  have term (i : Fin n) :
      |correction R i x| * (orient (correction R i x) (radius R i))^(2*j+1) =
        -x * ((node R i)^j * (basis R i).eval (x^2)) := by
    rw [signed, correction, node, mul_right_comm, div_mul_cancel₀ _ (range hr i).1.ne']
    ring
  rw [Finset.sum_congr rfl (fun i _ => term i), ← Finset.mul_sum,
    interpolate hr x j lt, pow_succ, pow_mul]
  ring

end OddMoments
end
end Population
