import Mathlib.Analysis.Calculus.Deriv.Inverse
import OrbitLoss.Existence
import OrbitLoss.Sharpness

/-!
# Realizing the angular solutions in physical time

To measure elapsed time integrate the square of radius over angle. The
positive inverse radius has a positive minimum on a closed arc, so this
takes finite time. The resulting clock is increasing at rate at least one.
Its inverse is continuous and the inverse function theorem gives the
required angular speed in physical time.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {W T K : ℝ} {q y p : ℝ → ℝ}

/-- A physical clock for the curve y. Interior times give interior angles. -/
structure Clock (W T : ℝ) (y θ : ℝ → ℝ) : Prop where
  duration : W ≤ T
  sweep : Sweep T θ (fun t => (1 + y (θ t))^2)
  finish : θ T = W
  inside : MapsTo θ (Ioo 0 T) (Ioo 0 W)

private lemma inverse_clock (hW : 0 ≤ W) {τ : ℝ → ℝ} (hτ : Continuous τ) (h₀ : τ 0 = 0)
    (hd : ∀ s ∈ Icc 0 W, HasDerivAt τ ((1 + y s)^2)⁻¹ s)
    (hy : ∀ s ∈ Icc 0 W, 0 < 1 + y s) (hu : ∀ s ∈ Icc 0 W, y s ≤ 0) :
    ∃ θ, Clock W (τ W) y θ := by
  have grow (s : ℝ) (hs : s ∈ Ioo 0 W) : 0 ≤ ((1 + y s)^2)⁻¹ - 1 := by
    have hl := hy s (Ioo_subset_Icc_self hs)
    have h := hu s (Ioo_subset_Icc_self hs)
    rw [← one_div, sub_nonneg]
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have mono : MonotoneOn (fun s => τ s - s) (Icc 0 W) :=
    rising (g := fun s => ((1 + y s)^2)⁻¹ - 1) (hτ.sub continuous_id).continuousOn
      (fun s hs => (hd s (Ioo_subset_Icc_self hs)).sub (hasDerivAt_id' s)) grow
  have expand {a b : ℝ} (ha : a ∈ Icc 0 W) (hb : b ∈ Icc 0 W) :
      dist a b ≤ dist (τ a) (τ b) := by
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total a b with h|h
    · have h₁ := mono ha hb h
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [neg_le_abs (τ a - τ b)]
    · have h₁ := mono hb ha h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [le_abs_self (τ a - τ b)]
  have hw := right_mem_Icc.mpr hW
  have hz := left_mem_Icc.mpr hW
  have hdur : W ≤ τ W := by linarith [mono hz hw hW]
  let θ := Function.invFunOn τ (Icc 0 W)
  have inv (s : ℝ) (hs : s ∈ Icc 0 (τ W)) : θ s ∈ Icc 0 W ∧ τ (θ s) = s := by
    apply Function.invFunOn_pos
    exact intermediate_value_Icc hW hτ.continuousOn (by rwa [h₀])
  have hr {u : ℝ} (hu : u ∈ Icc 0 W) : θ (τ u) = u := by
    have h := expand (Function.invFunOn_apply_mem (f := τ) hu) hu
    rw [Function.invFunOn_apply_eq (f := τ) hu, dist_self] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  have hfirst : θ 0 = 0 := by simpa [h₀] using hr hz
  have hc : ContinuousOn θ (Icc 0 (τ W)) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa [(inv s hs).2, (inv t ht).2] using expand (inv s hs).1 (inv t ht).1
  have hmid : MapsTo θ (Ioo 0 (τ W)) (Ioo 0 W) := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := inv t (Ioo_subset_Icc_self ht)
    constructor
    · exact lt_of_le_of_ne h₁.1 fun he => by rw [← he,h₀] at h₂; linarith [ht.1]
    · exact lt_of_le_of_ne h₁.2 fun he => by rw [he] at h₂; linarith [ht.2]
  refine ⟨θ, hdur, ⟨hfirst,hc,?_,fun _ _ => sq_nonneg _⟩,hr hw,hmid⟩
  intro t ht
  have hin := Ioo_subset_Icc_self ht
  have hmem := Icc_mem_nhds ht.1 ht.2
  have hpos := hy _ (inv t hin).1
  have hh := HasDerivAt.of_local_left_inverse ((hc t hin).continuousAt hmem)
    (hd _ (inv t hin).1) (by positivity) (Filter.eventually_of_mem hmem (fun s hs => (inv s hs).2))
  simpa using hh

theorem clock_exists (hW : 0 ≤ W) (cy : ContinuousOn y (Icc 0 W))
    (hy : ∀ s ∈ Icc 0 W, 0 < 1 + y s) (hu : ∀ s ∈ Icc 0 W, y s ≤ 0) :
    ∃ T θ, Clock W T y θ := by
  let f := fun s => ((1 + held hW y s)^2)⁻¹
  have hf : Continuous f := by
    apply Continuous.inv₀ ((continuous_const.add (held_cont hW cy)).pow 2)
    intro s
    exact (pow_pos (hy _ (projIcc 0 W hW s).property) 2).ne'
  let τ := fun t => ∫ s in (0:ℝ)..t, f s
  have hτ : Continuous τ := continuous_iff_continuousAt.mpr fun t => (primitive hf t).continuousAt
  refine ⟨τ W, inverse_clock hW hτ (by simp [τ]) ?_ hy hu⟩
  intro s hs
  simpa only [τ, f, held_eq hW y hs] using primitive hf s

lemma Clock.maps {θ : ℝ → ℝ} (c : Clock W T y θ) : MapsTo θ (Icc 0 T) (Icc 0 W) := by
  intro t ht
  simpa only [c.finish] using c.sweep.range ht

lemma Clock.retime {θ : ℝ → ℝ} (c : Clock W T y θ)
    (d : Capped W K id q) (m : Motion W (fun _ => 1) q y p) :
    Capped T K θ (q ∘ θ) ∧ Motion T (fun t => (1 + y (θ t))^2) (q ∘ θ) (y ∘ θ) (p ∘ θ) := by
  have h := c.sweep
  constructor
  · refine ⟨by simp [h.start,d.start], ?_⟩
    intro s t hs hst ht
    have hs' : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
    have ht' : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
    exact d.change (c.maps hs').1 (h.monotone hs' ht' hst) (c.maps ht').2
  refine ⟨m.cy.comp h.cont c.maps, m.cp.comp h.cont c.maps,
    by simp [h.start,m.y0], by simp [h.start,m.p0], ?_, ?_⟩
  · intro t ht
    convert (m.dy (θ t) (c.inside ht)).comp t (h.speed t ht) using 1
    dsimp
    ring
  · intro t ht
    convert (m.dp (θ t) (c.inside ht)).comp t (h.speed t ht) using 1
    dsimp
    ring

end OrbitLoss
