import PeriodicFlow.Decay
import PeriodicFlow.LogPhysical

/-! Uniform Fourier decay on a closed space-time slab. Spatial lines
stay in the slab even at the two endpoint times. Thus the derivative
within the slab gives every spatial partial used for integration by parts. -/
namespace PeriodicFlow
open Set MeasureTheory
open scoped ContDiff

variable {start : Wind} {S T : ℝ} {v : ℝ → Wind} {p : ℝ → Scalar}

private abbrev domain (S : ℝ) : Set (ℝ × Place) := Icc 0 S ×ˢ univ

private theorem space_smooth (hs : 0 < S)
    (smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Place => v z.1 z.2) (domain S)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Place => spaceD (v z.1) i z.2) (domain S) := by
  let e : ℝ × Place := (0,Pi.single i 1)
  have unique : UniqueDiffOn ℝ (domain S) := (uniqueDiffOn_Icc hs).prod uniqueDiffOn_univ
  refine ((smooth.fderivWithin (m := ∞) unique (by simp)).clm_apply
    (contDiffOn_const (c := e))).congr ?_
  intro z hz
  have line : HasDerivAt (fun r : ℝ => z + r • e) e 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z
  have mem : ∀ r : ℝ, z + r • e ∈ domain S := by
    intro r
    refine ⟨?_,mem_univ _⟩
    simpa [e] using hz.1
  have h := (smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have ax := h.comp_hasDerivAt_of_eq 0 line (Filter.Eventually.of_forall mem) (by simp)
  simpa [Function.comp_def,e,spaceD] using ax.deriv

private theorem spatial_cap
    (smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Place => v z.1 z.2) (domain S)) :
    ∃ B : ℝ, ∀ t ∈ Icc (0:ℝ) S, ∀ k, ‖coefficient (v t) k‖ ≤ B := by
  have compact : IsCompact (cell 0) := isCompact_Icc
  have sub : Icc (0:ℝ) S ×ˢ cell 0 ⊆ domain S := prod_mono (Subset.refl _) (subset_univ _)
  obtain ⟨C,c⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn
    (smooth.continuousOn.mono sub)
  refine ⟨‖((2 * Real.pi) ^ 3 : ℝ)⁻¹‖ * (C * volume.real (cell 0)),?_⟩
  intro t ht k
  rw [coefficient,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_setIntegral_le_of_norm_le_const compact.measure_lt_top
  intro x hx
  rw [norm_smul,character_norm,one_mul]
  exact c (t,x) ⟨ht,hx⟩

private theorem uniform_decay (hs : 0 < S)
    (smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Place => v z.1 z.2) (domain S))
    (wind : ∀ t ∈ Icc (0:ℝ) S, SmoothWind (v t)) (j : ℕ) :
    ∃ B : ℝ, ∀ t ∈ Icc (0:ℝ) S, ∀ k, (1 + frequency k) ^ j * ‖coefficient (v t) k‖ ≤ B := by
  induction j generalizing v with
  | zero => simpa only [pow_zero,one_mul] using spatial_cap smooth
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih smooth wind
    choose D hD using (fun i : Fin 3 => ih (v := fun t => spaceD (v t) i)
      (space_smooth hs smooth i) (fun t ht => (wind t ht).partialD i))
    refine ⟨C + ∑ i,D i,?_⟩
    intro t ht k
    let r := frequency k
    let A := (1 + r) ^ j * ‖coefficient (v t) k‖
    have hr : 0 ≤ r := frequency_nonneg k
    have hA : 0 ≤ A := by unfold A; positivity
    have bound (i : Fin 3) : |(k i : ℝ)| * A ≤ D i := by
      have h := hD i t ht k
      rw [coefficient_partial (wind t ht),norm_smul,norm_mul,Complex.norm_I,
        one_mul,Complex.norm_intCast,mul_left_comm] at h
      exact h
    calc
      _ = A + r * A := by unfold A r; rw [pow_succ]; ring
      _ ≤ C + (∑ i, |(k i : ℝ)|) * A :=
        add_le_add (hC t ht k) (mul_le_mul_of_nonneg_right (frequency_le_sum k) hA)
      _ ≤ C + ∑ i,D i := by
        rw [Finset.sum_mul]
        exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => bound i)

/-- A single finite velocity mass cap works on the whole closed prefix. -/
theorem LogSlab.uniform (slab : LogSlab start S v p) (ht : 0 < T) (lt : T < S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) T, mass (coefficient (v t)) ≤ K := by
  have hs := ht.trans lt
  have wind (t : ℝ) (h : t ∈ Icc (0:ℝ) S) : SmoothWind (v t) := by
    have slice := (slab.solves _ h).space _ (right_mem_Icc.mpr h.1)
    exact ⟨slice.smooth,slice.periodic⟩
  obtain ⟨C,bound⟩ := uniform_decay hs slab.smoothVelocity wind 6
  let f := fun k => |C| * (1 / (1 + frequency k)^6)
  have nn (k : RefGrid) : 0 ≤ f k := by
    have hk := frequency_nonneg k
    unfold f
    positivity
  refine ⟨∑' k,f k,tsum_nonneg nn,?_⟩
  intro t h
  have mem := (Icc_subset_Icc le_rfl lt.le) h
  have ss : Summable fun k => ‖coefficient (v t) k‖ := by
    simpa using coefficient_rapid (wind t mem) 0
  refine ss.tsum_le_tsum ?_ (lattice_decay.mul_left |C|)
  intro k
  have hk := frequency_nonneg k
  unfold f
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (bound t mem k).trans (le_abs_self _)

end PeriodicFlow
