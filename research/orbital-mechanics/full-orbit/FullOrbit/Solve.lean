import HalfOrbit.Linear
import FullOrbit.Test

/-!
# Existence for the angular tests

A cutoff gives a bounded vector field for Picard iteration. Grönwall's
bound fixes a large enough cutoff before the construction starts.
-/

noncomputable section
namespace FullOrbit.Field
open Set Real HalfOrbit.Cutoff

variable {L : ℝ} (A : Field L)

private abbrev Triple := ℝ × ℝ × ℝ

private def flow (b R t : ℝ) (z : Triple) : Triple :=
  (clip R z.2.1, clip R z.2.2 - A.c t * clip R z.1,
    A.d t * b + A.e t * clip R z.1 + A.f t * clip R z.2.1)

private def size (b s : ℝ) := 1 + |A.d s * b| + |A.c s| + |A.e s| + |A.f s|

private lemma regular {b s K : ℝ} (R : ℝ) (h : A.size b s ≤ K) (hp : 0 ≤ K) :
    LipschitzWith ⟨K,hp⟩ (A.flow b R s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let W := dist x y
  have hw : 0 ≤ W := dist_nonneg
  have hx : |x.1 - y.1| ≤ W ∧ |x.2.1-y.2.1| ≤ W ∧ |x.2.2-y.2.2| ≤ W := by
    simp [W,Prod.dist_eq,Real.dist_eq]
  have u := (lip R _ _).trans hx.1
  have v := (lip R _ _).trans hx.2.1
  have w := (lip R _ _).trans hx.2.2
  have h₁ : 1+|A.c s| ≤ K := by
    unfold size at h
    linarith [abs_nonneg (A.d s*b),abs_nonneg (A.e s),abs_nonneg (A.f s)]
  have h₂ : |A.e s|+|A.f s| ≤ K := by
    unfold size at h
    linarith [abs_nonneg (A.d s*b),abs_nonneg (A.c s)]
  change dist (A.flow b R s x) (A.flow b R s y) ≤ K * W
  simp only [flow,Prod.dist_eq,Real.dist_eq,max_le_iff]
  refine ⟨v.trans (le_mul_of_one_le_left hw (by linarith [abs_nonneg (A.c s)])),?_,?_⟩
  · rw [sub_sub_sub_comm,← mul_sub]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    refine (add_le_add w (mul_le_mul_of_nonneg_left u (abs_nonneg _))).trans ?_
    simpa [add_mul] using mul_le_mul_of_nonneg_right h₁ hw
  rw [add_sub_add_comm,add_sub_add_left_eq_sub,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left u (abs_nonneg _))
    (mul_le_mul_of_nonneg_left v (abs_nonneg _)))
    (by simpa [add_mul] using mul_le_mul_of_nonneg_right h₂ hw)

private lemma estimate {b R s K : ℝ} (hr : 0 ≤ R) (h : A.size b s ≤ K)
    (hp : 0 ≤ K) (x : Triple) : ‖A.flow b R s x‖ ≤ K * ‖x‖ + K := by
  have h₀ : ‖A.flow b R s 0‖ ≤ K := by
    have hc : clip R 0 = 0 := fixed (by simpa using hr)
    simp only [flow,Prod.norm_def,Prod.fst_zero,Prod.snd_zero,Real.norm_eq_abs,hc,
      mul_zero,sub_zero,add_zero,abs_zero,max_le_iff]
    unfold size at h
    exact ⟨hp,hp,by linarith [abs_nonneg (A.c s),abs_nonneg (A.e s),abs_nonneg (A.f s)]⟩
  have hx := (A.regular R h hp).dist_le_mul x 0
  rw [dist_zero_right] at hx
  exact (norm_le_norm_sub_add _ (A.flow b R s 0)).trans
    (add_le_add (by rwa [← dist_eq_norm]) h₀)

private lemma capped {b R s K : ℝ} (hr : 0 ≤ R) (h : A.size b s ≤ K)
    (hp : 0 ≤ K) (x : Triple) : ‖A.flow b R s x‖ ≤ K * R + K := by
  let y : Triple := (clip R x.1,clip R x.2.1,clip R x.2.2)
  have hy : ‖y‖ ≤ R := by
    simp only [y,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨bound hr _,bound hr _,bound hr _⟩
  have he : A.flow b R s x = A.flow b R s y := by
    simp only [flow,y,fixed (bound hr _)]
  rw [he]
  exact (A.estimate hr h hp _).trans (by gcongr)

/-- Solve the test equations for arbitrary left data and source multiplier. -/
theorem solve (hl : 0 ≤ L) (a v j b : ℝ) :
    ∃ U : Test A, U.k 0 = a ∧ U.v 0 = v ∧ U.j 0 = j ∧ U.b = b := by
  have cs : ContinuousOn (A.size b) (Icc 0 L) :=
    (((continuousOn_const.add (A.cd.mul_const b).abs).add A.cc.abs).add A.ce.abs).add A.cf.abs
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl) cs
  let K := A.size b t
  have hk : 0 ≤ K := by unfold K size; positivity
  let X : Triple := (a,v,j)
  let R := gronwallBound ‖X‖ K K L
  have mg := gronwallBound_mono (norm_nonneg X) hk hk
  have hr : 0 ≤ R := (norm_nonneg X).trans ((gronwallBound_x0 ‖X‖ K K).ge.trans (mg hl))
  let M := K * R + K
  have hm : 0 ≤ M := by unfold M; positivity
  let start : Icc 0 L := ⟨0,left_mem_Icc.mpr hl⟩
  have pic : IsPicardLindelof (A.flow b R) start X ⟨M*L,by positivity⟩ 0 ⟨M,hm⟩ ⟨K,hk⟩ := {
    lipschitzOnWith := fun s hs => (A.regular R (ht hs) hk).lipschitzOnWith
    continuousOn := by
      intro z _
      exact continuousOn_const.prodMk ((continuousOn_const.sub (A.cc.mul_const _)).prodMk
        (((A.cd.mul_const _).add (A.ce.mul_const _)).add (A.cf.mul_const _)))
    norm_le := fun s hs z _ => A.capped hr (ht hs) hk z
    mul_max_le := by
      norm_num [start,max_eq_left hl]
      exact le_rfl
  }
  obtain ⟨Z,h₀,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change Z 0 = X at h₀
  have cz : ContinuousOn Z (Icc 0 L) := fun s hs => (hd s hs).continuousWithinAt
  have right (s : ℝ) (hs : s ∈ Ico 0 L) :
      HasDerivWithinAt Z (A.flow b R s (Z s)) (Ici s) s := by
    apply (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2)]
      with u hu hu'
    exact ⟨hs.1.trans hu,le_of_lt hu'⟩
  have boundZ := norm_le_gronwallBound_of_norm_deriv_right_le cz right
    (show ‖Z 0‖ ≤ ‖X‖ by rw [h₀]) (fun s hs => A.estimate hr (ht (Ico_subset_Icc_self hs)) hk (Z s))
  have raw (s : ℝ) (hs : s ∈ Ioo 0 L) :
      HasDerivAt Z ((Z s).2.1,(Z s).2.2 - A.c s * (Z s).1,
        A.d s * b + A.e s * (Z s).1 + A.f s * (Z s).2.1) s := by
    have hh := Ioo_subset_Icc_self hs
    have hz : ‖Z s‖ ≤ R := (boundZ s hh).trans (mg (by simpa using hh.2 : s-0 ≤ L))
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hz
    have he := (hd s hh).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    simpa only [flow,fixed hz.1,fixed hz.2.1,fixed hz.2.2] using he
  let U : Test A := {
    k := fun s => (Z s).1
    v := fun s => (Z s).2.1
    j := fun s => (Z s).2.2
    b := b
    ck := cz.fst
    cv := cz.snd.fst
    cj := cz.snd.snd
    dk := fun s h => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (raw s h)
    dv := fun s h => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (raw s h))
    dj := fun s h => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (raw s h))
  }
  exact ⟨U,by simp [U,h₀,X]⟩

end FullOrbit.Field
