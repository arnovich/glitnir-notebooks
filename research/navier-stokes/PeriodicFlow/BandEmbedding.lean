import PeriodicFlow.FullCost
import PeriodicFlow.OrderSeries

/-! Embed real shear coefficients in the two conjugate vertical Fourier bands.
Fields use the velocity divided by frequency, as in the error comparison. -/
noncomputable section
namespace PeriodicFlow

def inStrip (k : RefGrid) : Prop := (k 1 = 1 ∨ k 1 = -1) ∧ k 2 = 0

instance (k : RefGrid) : Decidable (inStrip k) := by unfold inStrip; infer_instance

def stripUnit (k : RefGrid) : RefSpace :=
  (frequency k)⁻¹ • EuclideanSpace.single (2:Fin 3) ((k 1:ℂ)/(2*Complex.I))

def stripField (f : ℤ → ℝ) (k : RefGrid) : RefSpace :=
  if inStrip k then f (k 0 * k 1) • stripUnit k else 0

def stripKeys (n : ℕ) := (bandKeys n).image (fun j => (![j,1,0] : RefGrid)) ∪
  (bandKeys n).image (fun j => (![-j,-1,0] : RefGrid))

theorem strip_rate {k : RefGrid} (h : inStrip k) :
    frequency k ^ 2 = bandRate (k 0 * k 1) := by
  obtain ⟨alt,hz⟩ := h
  rcases alt with hy | hy <;>
    simp [frequency,refVector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,hy,hz,
      bandRate,Complex.norm_intCast] <;> ring

theorem strip_ne {k : RefGrid} (h : inStrip k) : k ≠ 0 := by
  rintro rfl
  simp [inStrip] at h

theorem strip_support {n : ℕ} {f : ℤ → ℝ} (off : ∀ j ∉ bandKeys n, f j = 0) :
    ∀ k ∉ stripKeys n, stripField f k = 0 := by
  intro k hk
  by_cases inside : inStrip k
  · have h : k 0 * k 1 ∉ bandKeys n := by
      intro hj
      apply hk
      obtain ⟨alt,hz⟩ := inside
      rw [stripKeys, Finset.mem_union]
      rcases alt with hy | hy
      · exact Or.inl (Finset.mem_image.mpr ⟨_,hj,by ext i; fin_cases i <;> simp [hy,hz]⟩)
      exact Or.inr (Finset.mem_image.mpr ⟨_,hj,by ext i; fin_cases i <;> simp [hy,hz]⟩)
    simp [stripField,inside, off _ h]
  simp [stripField,inside]

theorem strip_vertical (f : ℤ → ℝ) : Vertical (stripField f) := by
  intro k hk
  by_cases h : inStrip k
  · refine ⟨h.1,h.2,?_,?_⟩ <;> simp [stripField,h,stripUnit,PiLp.smul_apply,EuclideanSpace.single]
  exact (hk (by simp [stripField,h])).elim

end PeriodicFlow
