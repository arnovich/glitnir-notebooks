module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Nonnegative kinetics on a finite time window

We need smoothness only at nonnegative states. First clip every input
coordinate to a compact interval and apply Picard–Lindelöf. The inward
condition prevents the solution from becoming negative. A weighted sum
and Grönwall's inequality then show that clipping never alters the field
along the solution. In particular no extension of a rational kinetic law
through a pole at a negative concentration is required.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Set Filter Topology
open scoped NNReal

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ι → ℝ}
  {w x₀ : ι → ℝ} {K T : ℝ} {z y : ℝ → ι → ℝ}

/-- The interval contains a right neighborhood of each point other than its end. -/
theorem right_window {t : ℝ} (ht : t ∈ Ico 0 T) : Icc 0 T ∈ 𝓝[≥] t :=
  mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

/-- On a compact set of nonnegative states one Lipschitz bound suffices. -/
theorem compact_lipschitz (smooth : ∀ x, 0 ≤ x → ContDiffAt ℝ 1 F x)
    {s : Set (ι → ℝ)} (hs : IsCompact s) (hpos : ∀ x ∈ s, 0 ≤ x) :
    ∃ k, LipschitzOnWith k F s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro x hx
  obtain ⟨k, u, hu, hl⟩ := (smooth x (hpos x hx)).exists_lipschitzOnWith
  exact ⟨k, u, mem_nhdsWithin_of_mem_nhds hu, hl⟩

/-- Two nonnegative solutions with the same initial value agree throughout
the time interval. No uniform Lipschitz assumption at infinity is needed. -/
theorem nonnegative_unique (smooth : ∀ x, 0 ≤ x → ContDiffAt ℝ 1 F x)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ HasDerivWithinAt z (F (z t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, 0 ≤ y t ∧ HasDerivWithinAt y (F (y t)) (Icc 0 T) t)
    (heq : z 0 = y 0) : EqOn z y (Icc 0 T) := by
  have cz : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).2.continuousWithinAt
  have cy : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).2.continuousWithinAt
  have hs := (isCompact_Icc.image_of_continuousOn cz).union
    (isCompact_Icc.image_of_continuousOn cy)
  obtain ⟨k, hl⟩ := compact_lipschitz smooth hs (by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (hz t ht).1
    · exact (hy t ht).1)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => z '' Icc 0 T ∪ y '' Icc 0 T) (fun _ _ => hl)
    cz (fun t ht => (hz t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (right_window ht))
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    cy (fun t ht => (hy t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (right_window ht))
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) heq

/-- Componentwise clipping to the interval from zero to R. -/
def clip (R : ℝ) (x : ι → ℝ) (i : ι) : ℝ := min (max (x i) 0) R

omit [Fintype ι] in
theorem clip_mem {R : ℝ} (hR : 0 ≤ R) (x : ι → ℝ) :
    clip R x ∈ Icc 0 (fun _ => R) :=
  ⟨fun _ => le_min (le_max_right _ _) hR, fun _ => min_le_right _ _⟩

theorem clip_lipschitz (R : ℝ) : LipschitzWith 1 (clip (ι := ι) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (by simp) dist_nonneg)).mpr
  intro i
  have he : LipschitzWith 1 (fun v : ι → ℝ => v i) := LipschitzWith.eval i
  exact ((he.max_const 0).min_const R).dist_le_mul x y

/-- The clipped field is bounded and globally Lipschitz. The radius in
Picard–Lindelöf can be chosen to cover any prescribed finite horizon. -/
theorem clipped_exists (smooth : ∀ x, 0 ≤ x → ContDiffAt ℝ 1 F x)
    {R : ℝ} (hR : 0 ≤ R) (x₀ : ι → ℝ) (hT : 0 ≤ T) :
    ∃ z : ℝ → ι → ℝ, z 0 = x₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt z (F (clip R (z t))) (Icc 0 T) t := by
  have hs : IsCompact (Icc (0 : ι → ℝ) (fun _ => R)) := isCompact_Icc
  obtain ⟨k, hl⟩ := compact_lipschitz smooth hs (fun _ hx => hx.1)
  obtain ⟨c, hc⟩ := hs.exists_bound_of_continuousOn hl.continuousOn
  let L : ℝ≥0 := ⟨c, (norm_nonneg _).trans (hc _ (clip_mem hR x₀))⟩
  let a : ℝ≥0 := ⟨L * T, mul_nonneg L.coe_nonneg hT⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hp : IsPicardLindelof (fun _ => F ∘ clip R) t₀ x₀ a 0 L (k * 1) := by
    refine ⟨fun _ _ => hl.comp (clip_lipschitz R).lipschitzOnWith (fun x _ => clip_mem hR x),
      fun _ _ => continuousOn_const, fun _ _ x _ => hc _ (clip_mem hR x), ?_⟩
    simp [t₀, a, max_eq_left hT]
    exact le_rfl
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [Fintype ι] in
/-- For a clipped solution, any nonpositive coordinate has nonnegative
derivative. Compare its negative with each line of positive slope
through the origin, then take the slope to zero. -/
theorem clipped_nonnegative
    (inward : ∀ x, 0 ≤ x → ∀ i, x i = 0 → 0 ≤ F x i)
    {R : ℝ} (hR : 0 ≤ R) (h0 : 0 ≤ z 0)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F (clip R (z t))) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, 0 ≤ z t := by
  intro t ht i
  have hd (s) (hs : s ∈ Icc 0 T) :=
    (hasDerivWithinAt_pi.mp (hz s hs) i).fun_neg
  have line (ε : ℝ) (hε : 0 < ε) : -(z t i) ≤ t * ε := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f := fun s => -(z s i)) (f' := fun s => -(F (clip R (z s)) i))
      (B := fun s => s * ε) (B' := fun _ => ε)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (right_window hs))
      (by simpa using h0 i) (fun _ => hasDerivAt_mul_const ε) ?_ ht
    intro s hs he
    have low : z s i ≤ 0 := neg_nonneg.mp (he.symm ▸ mul_nonneg hs.1 hε.le)
    have edge : clip R (z s) i = 0 := by
      rw [clip, max_eq_right low, min_eq_left hR]
    exact lt_of_le_of_lt (neg_nonpos.mpr (inward _ (clip_mem hR (z s)).1 i edge)) hε
  have zero : (0 : ℝ) ∈ closure (Ioi 0) := by simp
  have hc : ContinuousWithinAt (fun ε : ℝ => t * ε) (Ioi 0) 0 :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have h := ContinuousWithinAt.closure_le (f := fun _ => -(z t i)) zero
    continuousWithinAt_const hc line
  simpa using h

/-- A weighted sum along a clipped nonnegative solution still satisfies
the original linear growth bound. Grönwall yields a box independent of R. -/
theorem clipped_upper (hw : ∀ i, 1 ≤ w i) (hK : 0 ≤ K)
    (growth : ∀ x, 0 ≤ x → ∑ i, w i * F x i ≤ K * (1 + ∑ i, w i * x i))
    {R : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ z 0)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F (clip R (z t))) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ i, z t i ≤ (1 + ∑ j, w j * z 0 j) * Real.exp (K * T) := by
  let m := fun t => 1 + ∑ i, w i * z t i
  let d := fun t => ∑ i, w i * F (clip R (z t)) i
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt m (d t) (Icc 0 T) t := by
    refine HasDerivWithinAt.const_add 1 ?_
    exact HasDerivWithinAt.fun_sum (A := fun i s => w i * z s i)
      (fun i _ => (hasDerivWithinAt_pi.mp (hz t ht) i).const_mul (w i))
  have wp (i) : 0 ≤ w i := zero_le_one.trans (hw i)
  have bound (t) (ht : t ∈ Ico 0 T) : d t ≤ K * m t + 0 := by
    rw [add_zero]
    apply (growth _ (clip_mem hR (z t)).1).trans
    apply mul_le_mul_of_nonneg_left _ hK
    apply add_le_add_right
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (wp i)
    exact (min_le_left _ _).trans (max_le le_rfl (hpos t (Ico_subset_Icc_self ht) i))
  intro t ht i
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (f := m) (f' := d) (δ := m 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs _ hr =>
      ((hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (right_window hs)).liminf_right_slope_le hr)
    le_rfl bound t ht
  rw [sub_zero, gronwallBound_ε0] at hg
  have hm : 0 ≤ m 0 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => mul_nonneg (wp j) (hx j))
  calc
    z t i ≤ w i * z t i := le_mul_of_one_le_left (hpos t ht i) (hw i)
    _ ≤ ∑ j, w j * z t j := Finset.single_le_sum
      (f := fun j => w j * z t j) (fun j _ => mul_nonneg (wp j) (hpos t ht j))
      (Finset.mem_univ i)
    _ ≤ m t := le_add_of_nonneg_left zero_le_one
    _ ≤ m 0 * Real.exp (K * t) := hg
    _ ≤ m 0 * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left ht.2 hK)) hm

/-- A nonnegative solution exists on every finite forward interval.
The hypotheses concern only the vector field at nonnegative states. -/
theorem nonnegative_exists (smooth : ∀ x, 0 ≤ x → ContDiffAt ℝ 1 F x)
    (inward : ∀ x, 0 ≤ x → ∀ i, x i = 0 → 0 ≤ F x i)
    (hw : ∀ i, 1 ≤ w i) (hK : 0 ≤ K)
    (growth : ∀ x, 0 ≤ x → ∑ i, w i * F x i ≤ K * (1 + ∑ i, w i * x i))
    (hx : 0 ≤ x₀) (hT : 0 ≤ T) :
    ∃ z : ℝ → ι → ℝ, z 0 = x₀ ∧ ∀ t ∈ Icc 0 T,
      0 ≤ z t ∧ HasDerivWithinAt z (F (z t)) (Icc 0 T) t := by
  let R := (1 + ∑ i, w i * x₀ i) * Real.exp (K * T)
  have hR : 0 ≤ R := mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg
    fun i _ => mul_nonneg (zero_le_one.trans (hw i)) (hx i))) (Real.exp_pos _).le
  obtain ⟨z, h0, hz⟩ := clipped_exists smooth hR x₀ hT
  have hi : 0 ≤ z 0 := h0.symm ▸ hx
  have hp := clipped_nonnegative inward hR hi hz
  have hu := clipped_upper hw hK growth hR hi hp hz
  rw [h0] at hu
  refine ⟨z, h0, fun t ht => ⟨hp t ht, ?_⟩⟩
  have same : clip R (z t) = z t := by
    funext i
    have lo : 0 ≤ z t i := hp t ht i
    have up : z t i ≤ R := hu t ht i
    rw [clip, max_eq_left lo, min_eq_left up]
  exact same ▸ hz t ht

end Bridge
