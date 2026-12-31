import PeriodicFlow.Jet
import PeriodicFlow.Differential
import PeriodicFlow.TimeField

/-! Joint space-time smoothness of Fourier synthesis. The derivative of one term
splits into four columns. Their uniform summable envelopes justify differentiating
the series, and each resulting coefficient family again has the required jets. -/

noncomputable section
namespace PeriodicFlow

open Set
open scoped ContDiff

private abbrev ST := ℝ × (Fin 3 → ℝ)
private abbrev slab (T : ℝ) : Set ST := Ioo 0 T ×ˢ univ

private def clock : ST →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
private def coord (i : Fin 3) : ST →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

private def wavePhase (k : RefGrid) : ST →L[ℝ] ℂ :=
  ∑ j : Fin 3, (coord j).smulRight (Complex.I * (k j : ℂ))

private theorem wave_character (k : RefGrid) :
    (fun z : ST => refCharacter k z.2) = fun z => Complex.exp (wavePhase k z) := by
  funext z
  unfold refCharacter wavePhase
  rw [Complex.ofReal_sum, Finset.sum_mul, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (↑((k j : ℝ) * z.2 j) : ℂ) * Complex.I = z.2 j • (Complex.I * (k j : ℂ))
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.real_smul]
  ring

variable {a b : ℝ → Spectrum} {T : ℝ} {n : ℕ}

private def spatialCol (a : ℝ → Spectrum) (j : Fin 3) : ℝ → Spectrum :=
  fun t k => (Complex.I * (k j : ℂ)) • a t k

private theorem smooth_col (ha : SmoothPath frequency T a) (j : Fin 3) :
    SmoothPath frequency T (spatialCol a j) := by
  intro m
  obtain ⟨_, f, hf, sf, bf⟩ := ha (m+1)
  refine ⟨fun k => (continuousOn_const (c := frequency k ^ m)).smul
    ((continuousOn_const (c := Complex.I * (k j : ℂ))).smul (ha.base.cont k)),
    f, hf, sf, ?_⟩
  intro t ht k
  refine le_trans ?_ (bf t ht k)
  simp only [spatialCol, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Real.norm_of_nonneg (pow_nonneg (frequency_nonneg _) _), pow_succ,
    Real.norm_of_nonneg (frequency_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (refVector k) j) (norm_nonneg _))
    (pow_nonneg (frequency_nonneg _) _)

theorem jet_col (ha : TimeJet T n a) (j : Fin 3) :
    TimeJet T n (spatialCol a j) := by
  induction n generalizing a with
  | zero => exact smooth_col ha.base j
  | succ n ih =>
    obtain ⟨h, b, d, jet⟩ := ha
    exact ⟨smooth_col h j, spatialCol b j, fun k s hs =>
      (d k s hs).const_smul (Complex.I * (k j : ℂ)), ih jet⟩

private def jointTerm (a b : ℝ → Spectrum) (k : RefGrid) (z : ST) : ST →L[ℝ] RefSpace :=
  clock.smulRight (refCharacter k z.2 • b z.1 k) +
    ∑ j : Fin 3, (coord j).smulRight (refCharacter k z.2 • spatialCol a j z.1 k)

private theorem joint_term_deriv
    (diff : ∀ k, ∀ t ∈ Ioo (0:ℝ) T, HasDerivAt (fun s => a s k) (b t k) t)
    (k : RefGrid) (z : ST) (hz : z ∈ slab T) :
    HasFDerivAt (fun y : ST => refCharacter k y.2 • a y.1 k) (jointTerm a b k z) z := by
  have hc : HasFDerivAt (fun y : ST => refCharacter k y.2)
      (refCharacter k z.2 • wavePhase k) z := by
    have eq := congrFun (wave_character k) z
    rw [wave_character, show refCharacter k z.2 = _ from eq]
    exact (wavePhase k).hasFDerivAt.cexp
  have ht := (diff k z.1 hz.1).hasFDerivAt.comp z hasFDerivAt_fst
  refine (hc.smul ht).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  simp only [jointTerm, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smulRight_apply, sum_apply, wavePhase,
    smul_eq_mul, mul_smul, Finset.sum_smul, Finset.smul_sum, spatialCol]
  congr 1
  · exact smul_comm _ _ _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_assoc, smul_comm (refCharacter _ _), mul_smul]
  rfl

private theorem col_norm (f : ST →L[ℝ] ℝ) (hf : ∀ z, ‖f z‖ ≤ ‖z‖) (x : RefSpace) :
    ‖f.smulRight x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_right (hf z) (norm_nonneg _)

private theorem term_norm (k : RefGrid) (z : ST) :
    ‖jointTerm a b k z‖ ≤ ‖b z.1 k‖ + 3 * ‖velocity frequency (a z.1) k‖ := by
  unfold jointTerm
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (col_norm _ (fun y => show ‖y.1‖ ≤ max ‖y.1‖ ‖y.2‖ from le_max_left _ _) _).trans ?_
    rw [norm_smul, character_norm, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 3, ‖velocity frequency (a z.1) k‖ := by
      apply Finset.sum_le_sum
      intro j _
      have h (y : ST) : ‖coord j y‖ ≤ ‖y‖ :=
        (norm_le_pi_norm y.2 j).trans (le_max_right _ _)
      refine (col_norm (coord j) h _).trans ?_
      rw [norm_smul, character_norm, one_mul, spatialCol, norm_smul, norm_mul,
        Complex.norm_I, one_mul, velocity, norm_smul, Real.norm_of_nonneg (frequency_nonneg _)]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (refVector k) j) (norm_nonneg _)
    _ = _ := by simp

def allCols (a b : ℝ → Spectrum) (z : ST) : ST →L[ℝ] RefSpace :=
  clock.smulRight (field (b z.1) z.2) +
    ∑ j : Fin 3, (coord j).smulRight (field (spatialCol a j z.1) z.2)

private theorem joint_sum (ha : SmoothPath frequency T a) (hb : SmoothPath frequency T b)
    (z : ST) (hz : z ∈ slab T) :
    HasSum (fun k => jointTerm a b k z) (allCols a b z) := by
  have ht := Ioo_subset_Icc_self hz.1
  have sa := ha.atTime frequency_nonneg z.1 ht
  have sb := hb.atTime frequency_nonneg z.1 ht
  have time := (rapid_field_sum sb z.2).mapL (ContinuousLinearMap.smulRightL ℝ ST RefSpace clock)
  have spatial := hasSum_sum (s := Finset.univ) (fun j _ =>
    (rapid_field_sum (rapid_partial sa j) z.2).mapL
      (ContinuousLinearMap.smulRightL ℝ ST RefSpace (coord j)))
  exact time.add spatial

theorem joint_deriv (ha : SmoothPath frequency T a) (hb : SmoothPath frequency T b)
    (diff : ∀ k, ∀ t ∈ Ioo (0:ℝ) T, HasDerivAt (fun s => a s k) (b t k) t)
    (z : ST) (hz : z ∈ slab T) :
    HasFDerivAt (fun y : ST => field (a y.1) y.2) (allCols a b z) z := by
  obtain ⟨f, _, sf, hf⟩ := hb.base.dom
  obtain ⟨g, _, sg, hg⟩ := ha.velocities.base.dom
  have major (k : RefGrid) (y : ST) (hy : y ∈ slab T) :
      ‖jointTerm a b k y‖ ≤ f k + 3 * g k := by
    have ht := Ioo_subset_Icc_self hy.1
    exact (term_norm (a := a) (b := b) k y).trans (add_le_add (hf _ ht k)
      (mul_le_mul_of_nonneg_left (hg _ ht k) (by norm_num)))
  have diff' := hasFDerivAt_tsum_of_isPreconnected
    (𝕜 := ℝ) (s := slab T) (E := ST) (F := RefSpace) (u := fun k => f k + 3 * g k)
    (f := fun k (y : ST) => refCharacter k y.2 • a y.1 k) (f' := jointTerm a b)
    (sf.add (sg.mul_left 3)) (isOpen_Ioo.prod isOpen_univ)
    (isPreconnected_Ioo.prod isPreconnected_univ) (joint_term_deriv diff) major hz
    (field_series (ha.base.series _ (Ioo_subset_Icc_self hz.1)) z.2) hz
  exact diff'.congr_fderiv (joint_sum ha hb z hz).tsum_eq

private theorem base_joint (ha : Regular T a) :
    ContinuousOn (fun z : ST => field (a z.1) z.2) (slab T) := by
  obtain ⟨f, _, hf, bound⟩ := ha.dom
  refine continuousOn_tsum (f := fun k (z : ST) => refCharacter k z.2 • a z.1 k) ?_ hf ?_
  · intro k
    have hc : Continuous (fun z : ST => refCharacter k z.2) := by
      rw [wave_character]
      exact (wavePhase k).continuous.cexp
    exact hc.continuousOn.smul ((ha.cont k).comp' continuous_fst.continuousOn
      (fun z hz => Ioo_subset_Icc_self hz.1))
  intro k z hz
  rw [norm_smul, character_norm, one_mul]
  exact bound _ (Ioo_subset_Icc_self hz.1) k

theorem joint_finite (ha : TimeJet T n a) :
    ContDiffOn ℝ n (fun z : ℝ × (Fin 3 → ℝ) => field (a z.1) z.2)
      (Ioo 0 T ×ˢ univ) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact base_joint ha.base.base
  | succ n ih =>
    have prev := ha.pred
    obtain ⟨h, b, d, jet⟩ := ha
    have der := joint_deriv h jet.base d
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ)]
    refine ⟨fun z hz => (der z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    have hc : ContDiffOn ℝ n (allCols a b) (slab T) := by
      unfold allCols
      apply ContDiffOn.add
      · exact contDiffOn_const.smulRight (ih jet)
      apply ContDiffOn.sum
      intro j _
      exact contDiffOn_const.smulRight (ih (jet_col prev j))
    exact hc.congr (fun z hz => (der z hz).fderiv)

/-- All time jets with all spatial moments suffice for joint smoothness. -/
theorem joint_field (jets : ∀ n : ℕ, TimeJet T n a) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => field (a z.1) z.2)
      (Ioo 0 T ×ˢ univ) :=
  contDiffOn_infty.mpr (fun n => joint_finite (jets n))

end PeriodicFlow
