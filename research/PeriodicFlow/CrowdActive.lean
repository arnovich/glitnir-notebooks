import PeriodicFlow.CrowdCharge
import PeriodicFlow.CrowdExcess
import PeriodicFlow.CrowdRemote
import PeriodicFlow.CrowdWeak
import PeriodicFlow.FanThreshold

/-! Discard short, remote and weak exchanges at a cost of at most
one part in 1200 of the palinstrophy for each class. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped Classical

/-- A fixed range of carrier lengths determined by the initial field. -/
def crowdRange (Z : Spectrum) : Fan := fun k q =>
  frequency q < frequency k ∧ ¬ fanShort (fanRadius Z (1/1200)) k q ∧
  frequency (k-q)^2 < (1+1200*crowdRemotePrice Z)*frequency q^3

/-- Require enough positive work relative to the output mode. -/
def crowdActive (Z : Spectrum) (V : Spectrum) : Fan :=
  crowdStrong (crowdRange Z) (1/32400) V

theorem crowd_active_order (Z V : Spectrum) (k q : RefGrid) (h : crowdActive Z V k q) :
    frequency q ≤ frequency k := h.1.1.le

private theorem active_split (N : ℝ) (V : Spectrum) (A B C : Fan)
    (cover : ∀ k q, A k q → B k q ∨ C k q) :
    fanAbs N A V ≤ fanAbs N B V + fanAbs N C V := by
  unfold fanAbs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  split
  · rename_i h
    rcases cover k q h with b | c
    · rw [ite_eq_left b]
      exact le_add_of_nonneg_right (by split <;> positivity)
    rw [ite_eq_left c]
    exact le_add_of_nonneg_left (by split <;> positivity)
  split_ifs <;> positivity

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {t T : ℝ}
    (rule : FanAbsorbRule) (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T)
include rule cut data ht

/-- The entire positive work lost in the selection fits the stated budget,
even if some discarded exchanges belong to more than one class. -/
theorem crowd_omitted :
    let V := velocity frequency (u t)
    fanAbs (2^n) (fun k q => crowdPositive V k q ∧ ¬ crowdActive Z V k q) V ≤
      (1/400) * residenceViscosity (2^n) u t := by
  intro V
  let S : Fan := fun k q => frequency q ≤ frequency k ∧ fanShort (fanRadius Z (1/1200)) k q
  let R := 1+1200*crowdRemotePrice Z
  let D : Fan := fun k q => frequency q ≤ frequency k ∧ R * frequency q^3 ≤ frequency (k-q)^2
  let W := crowdWeak (1/32400) V
  let P := residenceViscosity (2^n) u t
  have short : fanAbs (2^n) S V ≤ (1/1200)*P := by
    have he := fan_radius_pos Z (by norm_num : (0:ℝ) < 1/1200)
    exact fan_trim rule cut data ht (by positivity) (by norm_num) (fan_radius_cap Z (1/1200))
      S (fun _ _ h => h.1) (fan_ball he.le _ S (fun _ _ h => h.2))
  have remote : fanAbs (2^n) D V ≤ (1/1200)*P := by
    have nn := crowd_remote_nonneg Z
    have hr : 0 < R := by unfold R; positivity
    have cost := crowd_remote_cube cut data ht hr D (fun _ _ h => h)
    apply le_of_mul_le_mul_left _ hr
    unfold R at cost ⊢
    unfold P V
    linarith only [cost,rise_viscosity_nonneg ((2:ℝ)^n) u t]
  have weak : fanAbs (2^n) W V ≤ (1/1200)*P := by
    have bound := crowd_weak ((2:ℝ)^n) u t (by norm_num : (0:ℝ) ≤ 1/32400)
    norm_num at bound
    exact bound
  refine le_trans (active_split _ V _ S (fun k q => D k q ∨ W k q) ?_) ?_
  · intro k q h
    by_cases small : fanShort (fanRadius Z (1/1200)) k q
    · exact Or.inl ⟨h.1.1.le,small⟩
    right
    rcases lt_or_ge (frequency (k-q)^2) (R * frequency q^3) with near | far
    · exact Or.inr ⟨h.1,le_of_not_gt (fun strong => h.2 ⟨⟨h.1.1,small,near⟩,strong⟩)⟩
    exact Or.inl ⟨h.1.1.le,far⟩
  have rest := active_split ((2:ℝ)^n) V (fun k q => D k q ∨ W k q) D W (fun _ _ h => h)
  change _ ≤ (1/400)*P
  linarith only [short,remote,weak,rest]

theorem crowd_active :
    let V := velocity frequency (u t)
    residenceTransfer (2^n) u t ≤ fanAbs (2^n) (crowdActive Z V) V +
      (1/400)*residenceViscosity (2^n) u t := by
  intro V
  exact (crowd_remainder cut data ht (crowdActive Z V)).trans
    (add_le_add le_rfl (crowd_omitted rule cut data ht))

theorem crowd_active_cover :
    CrowdCovers 1 (2^n) u t (crowdActive Z (velocity frequency (u t))) := by
  refine ⟨crowd_active_order Z _,(crowd_active rule cut data ht).trans ?_⟩
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num) (rise_viscosity_nonneg _ _ _))

end PeriodicFlow
