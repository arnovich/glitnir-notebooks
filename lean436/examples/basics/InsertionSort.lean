/-!
# Why insertion sort is correct

To sort a list of natural numbers, sort the tail and insert the head where
it belongs. For example, sorting the tail of `[3, 1, 3, 2]` gives
`[1, 2, 3]`. Inserting the first `3` gives `[1, 2, 3, 3]`.

There are two things to prove: the output is in nondecreasing order, and it
contains the same elements with the same multiplicities. Lean expresses
these as `List.Pairwise (· ≤ ·)` and `List.Perm`. The two arguments meet
at `insertion_sort_correct`.
-/

namespace InsertionSort

/-- Put a number before the first element greater than or equal to it. -/
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

/-- Sort the tail first, then insert the head into the result. -/
def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (insertionSort xs)

/-!
## Keep the output ordered

When `x ≤ y`, the new head `x` is at most `y` and, by transitivity,
at most every number after `y`. Otherwise `y` stays in front. We
need to know that `y` is still at most everything after it, including
the newly inserted `x`. The first lemma establishes that lower bound.
-/

/-- Inserting a number above a lower bound preserves that bound. -/
theorem insert_preserves_bound (lo x : Nat) (xs : List Nat) (hx : lo ≤ x)
    (hxs : ∀ z ∈ xs, lo ≤ z) : ∀ z ∈ insert x xs, lo ≤ z := by
  induction xs with
  | nil => simpa [insert] using hx
  | cons y ys ih =>
    have hy := hxs y (by simp)
    have hys : ∀ z ∈ ys, lo ≤ z := fun z hz => hxs z (List.mem_cons_of_mem y hz)
    by_cases hxy : x ≤ y
    · simpa [insert, hxy, List.forall_mem_cons] using And.intro hx hxs
    · simpa [insert, hxy, List.forall_mem_cons] using And.intro hy (ih hys)

/-- Inserting a number into an ordered list keeps it ordered. -/
theorem insert_sorted (x : Nat) (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (insert x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil =>
    simp [insert]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    by_cases hxy : x ≤ y
    · rw [insert, ite_eq_left hxy]
      apply List.pairwise_cons.mpr
      constructor
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact Nat.le_trans hxy (hy z hz)
      · exact h
    · rw [insert, ite_eq_right hxy]
      apply List.pairwise_cons.mpr
      constructor
      · exact insert_preserves_bound y x ys (Nat.le_of_lt (Nat.lt_of_not_ge hxy)) hy
      · exact ih hys

/-- The output of insertion sort is in ascending order. -/
theorem insertion_sort_sorted (xs : List Nat) :
    (insertionSort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertionSort]
  | cons x xs ih =>
    exact insert_sorted x (insertionSort xs) ih

/-!
## Keep every element

Compare `insert x xs` with `x :: xs`, which keeps the same elements by
putting `x` at the very front. If insertion goes into the tail, first
use the induction hypothesis there. Then swap the first two elements
to move `x` from second place to first. This gives a permutation proof
even when several elements are equal.
-/

/-- Insertion rearranges the list obtained by putting the number at the front. -/
theorem insert_perm (x : Nat) (xs : List Nat) :
    (insert x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    by_cases hxy : x ≤ y
    · rw [insert, ite_eq_left hxy]
    · rw [insert, ite_eq_right hxy]
      exact (ih.cons y).trans (List.Perm.swap x y ys)

/-- Insertion sort preserves all input elements, including duplicates. -/
theorem insertion_sort_perm (xs : List Nat) : (insertionSort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    exact (insert_perm x (insertionSort xs)).trans (ih.cons x)

/-!
## Put the guarantees together

Open the Lean source in VS Code with Glitnir. In **Explore → Claim graph**,
select `insertion_sort_correct` and follow its two dependencies. Then select
`insert_sorted` and choose **View proof steps**. If the **Derivation** tab
has no recording, choose **Show proof steps**.

The proof first splits into empty and nonempty lists. In the nonempty case,
the comparison decides where insertion happens. **Steps** follows the proof
as written. **Tree** shows the nested goals.
-/

/-- Insertion sort returns an ordered permutation of any list of natural numbers. -/
theorem insertion_sort_correct (xs : List Nat) :
    (insertionSort xs).Pairwise (· ≤ ·) ∧ (insertionSort xs).Perm xs := by
  constructor
  · exact insertion_sort_sorted xs
  · exact insertion_sort_perm xs

end InsertionSort
