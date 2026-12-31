import SAIF.Model

/-! # Uniqueness with a positive feedback denominator

The two trajectories have compact images. A single Lipschitz constant
on their union suffices even if the vector field is singular elsewhere.
-/

namespace SAIF
open Set
open scoped NNReal

/-- Every time before the right endpoint admits a right derivative. -/
private theorem right_derivative {L a b : ℝ} {X : ℝ → State} (h : solves L a b X)
    (t : ℝ) (ht : t ∈ Ico a b) :
    HasDerivWithinAt X (field L (X t)) (Ici t) t :=
  (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- A solution on the positive-denominator domain is determined by its initial state. -/
theorem phase_unique {L a b : ℝ} {X Y : ℝ → State}
    (hX : solves L a b X) (hY : solves L a b Y) (hXa : X a = Y a)
    (posX : ∀ t ∈ Icc a b, 0 < kappa + X t 3)
    (posY : ∀ t ∈ Icc a b, 0 < kappa + Y t 3)
    (smooth : ∀ s : Set State, IsCompact s → (∀ p ∈ s, 0 < kappa + p 3) →
      ∃ K : ℝ≥0, LipschitzOnWith K (field L) s) :
    EqOn X Y (Icc a b) := by
  let S := X '' Icc a b ∪ Y '' Icc a b
  have compact : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hX.continuous).union
      (isCompact_Icc.image_of_continuousOn hY.continuous)
  have positive : ∀ p ∈ S, 0 < kappa + p 3 := by
    rintro p (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact posX t ht
    · exact posY t ht
  obtain ⟨K, lip⟩ := smooth S compact positive
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => field L) (s := fun _ => S) (K := K) (fun _ _ => lip)
    hX.continuous (right_derivative hX)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hY.continuous (right_derivative hY)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) hXa

end SAIF
