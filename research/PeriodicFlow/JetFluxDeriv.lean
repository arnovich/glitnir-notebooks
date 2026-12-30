import PeriodicFlow.InitialSpectrum
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Polarization of the time derivative of the full Fourier flux. All
convolution pairs are retained, including zero frequencies. -/

namespace PeriodicFlow
open Set
open scoped InnerProductSpace

variable {T t : ℝ} {a b : ℝ → Spectrum}

private theorem inner_deriv (n : RefSpace) {z : ℝ → RefSpace} {d : RefSpace}
    (hd : HasDerivAt z d t) :
    HasDerivAt (fun s => ⟪n, z s⟫_ℂ) ⟪n, d⟫_ℂ t := by
  simpa only [inner_zero_left, add_zero] using
    HasDerivAt.inner ℂ (hasDerivAt_const t n) hd

private theorem leray_deriv (n : RefSpace) {z : ℝ → RefSpace} {d : RefSpace}
    (hd : HasDerivAt z d t) : HasDerivAt (fun s => leray n (z s)) (leray n d) t :=
  hd.sub ((inner_deriv n hd).smul_const n)

private theorem pair_deriv (k p : RefGrid)
    (diff : ∀ q, HasDerivAt (fun z => a z q) (b t q) t) :
    HasDerivAt (fun z => weightedPair refDirection (a z) (a z) k p)
      (weightedPair refDirection (a t) (b t) k p +
       weightedPair refDirection (b t) (a t) k p) t := by
  by_cases hk : k = 0
  · simp only [weightedPair, hk, ↓reduceIte, add_zero]
    exact hasDerivAt_const _ _
  let n := refDirection k
  have hp := (inner_deriv n (diff p)).smul (leray_deriv n (diff (k-p)))
  have hq := (inner_deriv n (diff (k-p))).smul (leray_deriv n (diff p))
  simp only [weightedPair, hk, ↓reduceIte]
  convert (hp.add hq).const_smul (1 / 2 : ℂ) using 1
  unfold n
  simp only [smul_add]
  abel

/-- At fixed output, one input contributes a summable envelope and the other
is uniformly bounded by its total envelope mass. -/
private theorem pair_majorant (ha : Regular T a) (hb : Regular T b) (k : RefGrid) :
    ∃ f : RefGrid → ℝ, Summable f ∧ ∀ p, ∀ s ∈ Ioo (0 : ℝ) T,
      ‖weightedPair refDirection (a s) (b s) k p‖ ≤ f p := by
  obtain ⟨f, hf0, hf, fm⟩ := ha.dom
  obtain ⟨g, hg0, hg, gm⟩ := hb.dom
  refine ⟨_, (hf.mul_right (∑' q, g q)).div_const 2, ?_⟩
  intro p s hs
  have hs' := Ioo_subset_Icc_self hs
  have bound : ‖b s (k-p)‖ ≤ ∑' q, g q :=
    (gm s hs' _).trans (hg.le_tsum _ (fun q _ => hg0 q))
  by_cases hk : k = 0
  · rw [weightedPair, ite_eq_left hk, norm_zero]
    exact div_nonneg (mul_nonneg (hf0 p) ((norm_nonneg _).trans bound)) (by norm_num)
  rw [weightedPair, ite_eq_right hk]
  exact (leray_average (ref_direction_unit k hk) _ _).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul (fm s hs' p) bound (norm_nonneg _) (hf0 p)) (by norm_num))

/-- The derivative is expressed entirely in terms of diagonal fluxes. This
keeps higher derivatives within the same class of regular paths. -/
theorem flux_derivative (ha : Regular T a) (hb : Regular T b)
    (diff : ∀ k, ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt (fun z => a z k) (b s k) s)
    (k : RefGrid) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun z => flux refDirection (a z) k)
      ((flux refDirection (a t + b t) - flux refDirection (a t) - flux refDirection (b t)) k)
      t := by
  obtain ⟨f, hf, fm⟩ := pair_majorant ha hb k
  obtain ⟨g, hg, gm⟩ := pair_majorant hb ha k
  have aser := ha.series t (Ioo_subset_Icc_self ht)
  have bser := hb.series t (Ioo_subset_Icc_self ht)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun p z => weightedPair refDirection (a z) (a z) k p)
    (g' := fun p z => weightedPair refDirection (a z) (b z) k p +
      weightedPair refDirection (b z) (a z) k p)
    (hf.add hg) isOpen_Ioo isPreconnected_Ioo
    (fun p s hs => pair_deriv (a := a) (b := b) k p (fun q => diff q s hs))
    (fun p s hs => (norm_add_le _ _).trans (add_le_add (fm p s hs) (gm p s hs)))
    ht ((convolution_bound refDirection _ _ ref_direction_unit aser aser).1 k) ht
  rw [((convolution_bound refDirection _ _ ref_direction_unit aser bser).1 k).tsum_add
      ((convolution_bound refDirection _ _ ref_direction_unit bser aser).1 k)] at h
  convert h.const_smul (-Complex.I) using 1
  · rfl
  change _ = (-Complex.I) •
    (bilinear refDirection (a t) (b t) k + bilinear refDirection (b t) (a t) k)
  simp only [Pi.sub_apply, flux]
  rw [bilinear_add_left _ _ _ _ ref_direction_unit aser bser (mass_add _ _ aser bser).1,
    bilinear_add_right _ _ _ _ ref_direction_unit aser aser bser,
    bilinear_add_right _ _ _ _ ref_direction_unit bser aser bser]
  simp only [Pi.add_apply, smul_add]
  abel

end PeriodicFlow
