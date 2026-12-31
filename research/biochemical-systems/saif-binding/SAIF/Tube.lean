import SAIF.Faces

/-! # Affine tubes in a five-dimensional frame

A face estimate retains the sign of the diagonal coefficient. Replacing it by
its absolute value would lose the strong damping of the fast controller pool.
-/

namespace SAIF.Tube

open Set
noncomputable section

abbrev Row (α : Type) := Fin 5 → α
abbrev Mat (α : Type) := Row (Row α)

def dot {α : Type} [Add α] [Mul α] (u v : Row α) : α :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4

def mix {α : Type} [Add α] [Mul α] (m : Mat α) (v : Row α) : Row α :=
  fun i => dot (m i) v

def affine (a b : State) (s : ℝ) : State := fun i => a i + s * (b i - a i)

def cap (i j : Fin 5) (z : ℝ) : ℝ := if i = j then z else |z|

/-- The diagonal acts on the active face with its known sign. -/
theorem signed_row {i : Fin 5} {A K e r : State} {w : ℝ} (hw : |w| = 1)
    (onFace : w * e i = r i) (box : ∀ j, |e j| ≤ r j)
    (bound : ∀ j, cap i j (A j) ≤ K j) :
    w * dot A e ≤ dot K r := by
  have term (j : Fin 5) : w * (A j * e j) ≤ K j * r j := by
    have H := bound j
    by_cases hij : i = j
    · subst j
      rw [cap, ite_eq_left rfl] at H
      rw [mul_left_comm, onFace]
      exact mul_le_mul_of_nonneg_right H ((abs_nonneg _).trans (box _))
    · rw [cap, ite_eq_right hij] at H
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hw, one_mul, abs_mul]
      exact mul_le_mul H (box j) (abs_nonneg _) ((abs_nonneg _).trans H)
  simp only [dot, mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (term 0) (term 1))
    (term 2)) (term 3)) (term 4)

theorem interpolate_lt {a b k : State} {w d s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (lo : w + dot k a < d) (hi : w + dot k b < d) :
    w + dot k (affine a b s) < d := by
  have blend : w + dot k (affine a b s) =
      (1-s) * (w + dot k a) + s * (w + dot k b) := by
    simp only [dot, affine]
    ring
  rw [blend]
  rcases hs.2.lt_or_eq with h|h
  · linarith [mul_lt_mul_of_pos_left lo (sub_pos.mpr h), mul_le_mul_of_nonneg_left hi.le hs.1]
  · simpa [h] using hi

private def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Two endpoint tests per row control every normalized time in a slab. -/
theorem affine_tube {T : ℝ} {e d : ℝ → State} {a b w : State} {K : Mat ℝ}
    (hT : T ≤ 1) (hd : ∀ t ∈ Icc 0 T, ∀ i,
      HasDerivWithinAt (fun s => e s i) (d t i) (Icc 0 T) t)
    (start : ∀ i, |e 0 i| ≤ a i)
    (rows : ∀ t ∈ Icc 0 T, (∀ j, |e t j| ≤ affine a b t j) →
      ∀ i, ∃ A : State, |d t i - dot A (e t)| ≤ w i ∧ ∀ j, cap i j (A j) ≤ K i j)
    (lo : ∀ i, w i + dot (K i) a < b i - a i)
    (hi : ∀ i, w i + dot (K i) b < b i - a i) :
    ∀ t ∈ Icc 0 T, ∀ i, |e t i| ≤ affine a b t i := by
  let f (s : ℝ) (i : Fin 5 × Bool) := sign i.2 * e s i.1 - affine a b s i.1
  let g (s : ℝ) (i : Fin 5 × Bool) := sign i.2 * d s i.1 - (b i.1 - a i.1)
  have diff : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s => f s i) (g t i) (Icc 0 T) t := by
    intro t ht i
    have dr := ((hasDerivAt_id' t).mul_const (b i.1 - a i.1)).const_add (a i.1)
    simpa [f, g, affine, Pi.sub_def] using
      ((hd t ht i.1).const_mul (sign i.2)).sub (dr.hasDerivWithinAt (s := Icc 0 T))
  have box (t : ℝ) (ht : ∀ i, f t i ≤ 0) (j : Fin 5) : |e t j| ≤ affine a b t j := by
    apply abs_le.mpr
    constructor
    · simpa [f, sign, sub_nonpos, neg_le] using ht (j, false)
    · simpa [f, sign, sub_nonpos] using ht (j, true)
  have init : ∀ i, f 0 i ≤ 0 := by
    rintro ⟨i, _|_⟩
    · simpa [f, sign, affine, sub_nonpos, neg_le] using (abs_le.mp (start i)).1
    · simpa [f, sign, affine, sub_nonpos] using (abs_le.mp (start i)).2
  have inward : ∀ t ∈ Ico 0 T, (∀ i, f t i ≤ 0) → ∀ i, f t i = 0 → g t i < 0 := by
    rintro t ht all ⟨i, c⟩ hit
    have abs_sign : |sign c| = 1 := by cases c <;> simp [sign]
    obtain ⟨A, hA, hK⟩ := rows t (Ico_subset_Icc_self ht) (box t all) i
    have row := signed_row abs_sign (show sign c * e t i = affine a b t i from
      sub_eq_zero.mp hit) (box t all) hK
    have err := le_abs_self (sign c * (d t i - dot A (e t)))
    rw [abs_mul, abs_sign, one_mul] at err
    have strict := interpolate_lt (s := t) ⟨ht.1, ht.2.le.trans hT⟩ (lo i) (hi i)
    change sign c * d t i - (b i - a i) < 0
    linarith
  exact fun t ht => box t (faces diff init inward t ht)

end
end SAIF.Tube
