import PeriodicFlow.CrowdCriterion
import PeriodicFlow.CrowdSmooth

/-! Localize the necessary work to high sources that actually exceed
the logarithmic output count. The deletion can still use the full
allowance at each of these sources. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}

def crowdHeavy (N B H : ℝ) (Z V : Spectrum) (q : RefGrid) : Prop :=
  H < frequency q ∧ B * (frequency q^2 * Real.log (1 + frequency q^2)) <
    crowdDegree N (crowdActive Z V) q

def crowdDense (N B H : ℝ) (Z V : Spectrum) : Fan :=
  fun k q => crowdActive Z V k q ∧ crowdHeavy N B H Z V q

/-- All active steps from any fixed low range can be removed at a
cutoff-independent price in the logarithmic count. -/
theorem crowd_low_allowance (Z : Spectrum) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ) (V : Spectrum) (q : RefGrid), frequency q ≤ H →
      crowdDegree N (crowdActive Z V) q ≤ C * (frequency q^2 * Real.log (1 + frequency q^2)) := by
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have nn := zero_le_one.trans (crowd_reach_one Z)
  let L := 27 * crowdReach Z ^ 3
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L * H^4 / Real.log 2,by positivity,?_⟩
  intro N V q low
  refine (crowd_active_degree N Z V q).trans ?_
  by_cases zero : q = 0
  · subst q
    simp [frequency_zero]
  have y : 1 ≤ frequency q := lattice_gap q zero
  have lg := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ 1 + frequency q^2 by linarith only [one_le_pow₀ (n := 2) y])
  have scale := pow_le_pow_left₀ (frequency_nonneg q) low 4
  calc
    _ = L * frequency q^4 / Real.log 2 * (frequency q^2 * Real.log 2) := by
      change L * frequency q^6 = _
      field_simp
    _ ≤ _ := mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left scale hl) pos.le)
      (mul_le_mul_of_nonneg_left lg (sq_nonneg (frequency q))) (by positivity) (by positivity)

theorem crowd_dense_bound (absorb : FanAbsorbRule) {n : ℕ} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) {t : ℝ} (mt : t ∈ Icc (0:ℝ) T)
    {C H : ℝ} (bc : B ≤ C)
    (low : ∀ q : RefGrid, frequency q ≤ H →
      crowdDegree (2^n) (crowdActive Z (velocity frequency (z t))) q ≤
        C * (frequency q^2 * Real.log (1 + frequency q^2)))
    {A : Fan} (sparse : CrowdSparse (2^n) B A) :
    let V := velocity frequency (z t)
    crowdResidual (2^n) C z t ≤
      max 0 (fanAbs (2^n) (fun k q => crowdDense (2^n) B H Z V k q ∧ ¬ A k q) V -
        99/100 * residenceViscosity (2^n) z t) := by
  intro V
  let heavy := crowdHeavy (2^n) B H Z V
  let P : Fan := fun k q => if heavy q then A k q else crowdActive Z V k q
  have fit : CrowdSparse (2^n) C P := by
    constructor
    · intro k q h
      by_cases big : heavy q
      · exact sparse.1 k q (by simpa [P,big] using h)
      exact crowd_active_order Z V k q (by simpa [P,big] using h)
    intro q hq
    have pay := mul_le_mul_of_nonneg_right bc (mul_nonneg (sq_nonneg (frequency q))
      (Real.log_nonneg (le_add_of_nonneg_right (a := (1:ℝ)) (sq_nonneg (frequency q)))))
    by_cases big : heavy q
    · simpa [crowdDegree,P,big] using (sparse.2 q hq).trans pay
    have bound : crowdDegree (2^n) (crowdActive Z V) q ≤
        C * (frequency q^2 * Real.log (1 + frequency q^2)) := by
      rcases le_or_gt (frequency q) H with small | above
      · exact low q small
      exact (le_of_not_gt fun h => big ⟨above,h⟩).trans pay
    simpa [crowdDegree,P,big] using bound
  refine (crowd_tail absorb cut data mt fit).trans (max_le_max le_rfl (sub_le_sub ?_ le_rfl))
  refine fanAbs_mono _ _ fun k q h => ?_
  by_cases big : heavy q
  · exact ⟨⟨h.1,big⟩,fun sel => h.2 (by simpa [P,big] using sel)⟩
  exact (h.2 (by simpa [P,big] using h.1)).elim

/-- After any regular prefix there is a common interval of high work,
even when the most favorable admissible selection is removed from the
overcrowded sources beyond an arbitrary fixed frequency H. -/
theorem crowd_dense_late (absorb : FanAbsorbRule) (pay : CrowdPayRule) (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (st : s < T) (reg : LogRegular Z s) (hb : 0 ≤ B) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ a b : ℝ, s < a ∧ a < b ∧ b < T ∧ ∀ t ∈ Icc a b, ∀ A : Fan, CrowdSparse (2^n) B A →
      let V := velocity frequency (u n t)
      99/100 * residenceViscosity (2^n) (u n) t <
        fanAbs (2^n) (fun k q => crowdDense (2^n) B H Z V k q ∧ ¬ A k q) V := by
  obtain ⟨L,_,low⟩ := crowd_low_allowance Z H
  let C := max B L
  have hc : 0 ≤ C := hb.trans (le_max_left _ _)
  filter_upwards [(crowd_work_late pay rule cuts data ht fail hs st reg hc).eventually_gt_atTop 0]
    with n large
  have pos : ∃ t ∈ Ioo s T, 0 < crowdResidual (2^n) C (u n) t := by
    by_contra! h
    have zero : (∫ t in s..T, crowdSurplus (2^n) C (u n) t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := s) (b := T) (μ := volume)]
      apply intervalIntegral.integral_congr_Ioo_of_le st.le
      intro t mt
      have off := le_antisymm (h t mt) (le_max_left _ _)
      simp [crowdSurplus,off]
    exact large.ne zero.symm
  obtain ⟨r,mr,high⟩ := pos
  have cont := (crowd_residual_cont (cuts n) hc).continuousAt
    (Icc_mem_nhds (hs.trans mr.1) mr.2)
  have region := inter_mem (Ioo_mem_nhds mr.1 mr.2) (cont (lt_mem_nhds high))
  obtain ⟨l,h,mid,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp region
  obtain ⟨a,la,ar⟩ := exists_between mid.1
  obtain ⟨b,rb,bh⟩ := exists_between mid.2
  have ab := ar.trans rb
  refine ⟨a,b,(inside ⟨la,ab.trans bh⟩).1.1,ab,(inside ⟨la.trans ab,bh⟩).1.2,?_⟩
  intro t mt A sparse
  have here := inside ⟨la.trans_le mt.1,mt.2.trans_lt bh⟩
  have mem : t ∈ Icc (0:ℝ) T := ⟨(hs.trans here.1.1).le,here.1.2.le⟩
  have strict : 0 < crowdResidual (2^n) C (u n) t := here.2
  have bound (q : RefGrid) (h : frequency q ≤ H) :=
    (low ((2:ℝ)^n) (velocity frequency (u n t)) q h).trans
      (mul_le_mul_of_nonneg_right (le_max_right B L)
        (mul_nonneg (sq_nonneg (frequency q)) (Real.log_nonneg
          (le_add_of_nonneg_right (a := (1:ℝ)) (sq_nonneg (frequency q))))))
  have le := crowd_dense_bound absorb (cuts n) data mem (le_max_left B L) bound sparse
  exact sub_pos.mp ((lt_max_iff.mp (strict.trans_le le)).resolve_left (lt_irrefl _))

end PeriodicFlow
