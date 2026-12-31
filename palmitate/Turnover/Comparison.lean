module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-! A comparison principle for several competing bounds.
At a new joint minimum, at least one branch is minimal, including at ties.
Its derivative from the left cannot be positive. -/

@[expose] public section
open Set Filter Topology
namespace Turnover

/-- A positive derivative, with one-sided derivatives at window endpoints. -/
def Rising (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ d : ℝ, HasDerivWithinAt f d I x ∧ 0 < d

theorem no_rise_at_min {a b x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Icc a b) (ha : a < x)
    (hm : ∀ t ∈ Icc a b, f x ≤ f t) : ¬ Rising (Icc a b) f x := by
  rintro ⟨d, hd, hp⟩
  have hleft : Icc a b ∈ 𝓝[<] x :=
    mem_of_superset (Icc_mem_nhdsLT ha) (Icc_subset_Icc_right hx.2)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hd.mono_of_mem_nhdsWithin hleft)
  apply hp.not_ge
  apply le_of_tendsto ht
  filter_upwards [hleft, self_mem_nhdsWithin] with t ht htx
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm t ht))
    (sub_nonpos.mpr (le_of_lt htx))

/-- If the smallest of four smooth functions rises whenever below a
threshold, the threshold is preserved. No differentiability of a minimum
is required. -/
theorem four_bounds {a b k : ℝ} {f g h j : ℝ → ℝ}
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (ch : ContinuousOn h (Icc a b)) (cj : ContinuousOn j (Icc a b))
    (init : k ≤ f a ∧ k ≤ g a ∧ k ≤ h a ∧ k ≤ j a)
    (rise : ∀ x ∈ Icc a b,
      (f x < k → f x ≤ j x → Rising (Icc a b) f x) ∧
      (g x < k → g x ≤ f x → Rising (Icc a b) g x) ∧
      (h x < k → h x ≤ g x → Rising (Icc a b) h x) ∧
      (j x < k → j x ≤ h x → Rising (Icc a b) j x)) :
    ∀ t ∈ Icc a b, k ≤ f t ∧ k ≤ g t ∧ k ≤ h t ∧ k ≤ j t := by
  intro t ht
  let m := fun x => min (f x) (min (g x) (min (h x) (j x)))
  have cm : ContinuousOn m (Icc a b) := cf.inf (cg.inf (ch.inf cj))
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩ cm
  have hall (u) (hu : u ∈ Icc a b) : m x ≤ f u ∧ m x ≤ g u ∧ m x ≤ h u ∧ m x ≤ j u := by
    simpa only [m, le_min_iff] using isMinOn_iff.mp hm u hu
  suffices hk : k ≤ m x by
    simpa only [m, le_min_iff] using hk.trans (isMinOn_iff.mp hm t ht)
  by_contra! hlow
  have ha : a < x := hx.1.lt_of_ne (by
    rintro rfl
    exact hlow.not_ge (by simpa only [m, le_min_iff] using init))
  obtain ⟨hf, hg, hh, hj⟩ := rise x hx
  obtain ⟨lf, lg, lh, lj⟩ := hall x hx
  have hc : f x ≤ m x ∨ g x ≤ m x ∨ h x ≤ m x ∨ j x ≤ m x := by
    simpa only [m, min_le_iff] using (le_refl (m x))
  rcases hc with e | e | e | e
  · exact no_rise_at_min hx ha (fun u hu => e.trans (hall u hu).1)
      (hf (e.trans_lt hlow) (e.trans lj))
  · exact no_rise_at_min hx ha (fun u hu => e.trans (hall u hu).2.1)
      (hg (e.trans_lt hlow) (e.trans lf))
  · exact no_rise_at_min hx ha (fun u hu => e.trans (hall u hu).2.2.1)
      (hh (e.trans_lt hlow) (e.trans lg))
  · exact no_rise_at_min hx ha (fun u hu => e.trans (hall u hu).2.2.2)
      (hj (e.trans_lt hlow) (e.trans lh))

/-- Scalar version for a single stock. -/
theorem one_bound {a b k : ℝ} {f : ℝ → ℝ} (cf : ContinuousOn f (Icc a b))
    (init : k ≤ f a) (rise : ∀ x ∈ Icc a b, f x < k → Rising (Icc a b) f x)
    (t : ℝ) (ht : t ∈ Icc a b) : k ≤ f t :=
  (four_bounds cf cf cf cf ⟨init, init, init, init⟩ (fun x hx =>
    let p : f x < k → f x ≤ f x → Rising (Icc a b) f x := fun h _ => rise x hx h
    ⟨p, p, p, p⟩) t ht).1

end Turnover
