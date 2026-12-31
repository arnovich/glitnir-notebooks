import PeriodicFlow.OctaveObstruction
import PeriodicFlow.OctaveScore

/-! A continuation criterion with a fixed window chosen before the
subsequence of cutoffs. The obstruction direction uses late enstrophy
peaks and does not assume failure of the endpoint transfer limit. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

private theorem score_zero {N T W t : ℝ} {Z : Spectrum} {u : ℝ → Spectrum}
    (hw : 0 < W) (fit : 1/W ≤ t) (ht : t ≤ T)
    (quiet : ∀ x ∈ Icc (0:ℝ) T, ∀ R : ℝ, Real.sqrt W ≤ R →
      criticalBand N R (2*R) u x ≤ octaveFloor) : octaveScore Z N u t W = 0 := by
  have off (x : ℝ) (hx : x ∈ Icc (0:ℝ) T) (j : ℕ) :
      octaveActive N u (2^j*Real.sqrt W) x = 0 :=
    max_eq_left (sub_nonpos.mpr (quiet x hx _
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num)))))
  have zero {s v : ℝ} (hs : 0 ≤ s) (sv : s ≤ v) (hv : v ≤ T) (H : ℝ) (d : ℝ → ℝ) :
      (∫ x in s..v, octaveExchangeRate N u (Real.sqrt W) H (d x) x) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    rw [uIcc_of_le sv]
    intro x hx
    have mem := Icc_subset_Icc hs hv hx
    simp [octaveExchangeRate,octaveField,octavePotential,off x mem]
  have early := sub_nonneg.mpr fit
  have late : t-1/W ≤ t := sub_le_self _ (by positivity)
  unfold octaveScore octaveExchange
  simp only [zero le_rfl early (late.trans ht) _ (fun x => x-(t-1/W)),
    zero early late ht _ (fun _ => 0),add_zero,mul_zero,zero_mul]

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem regular_score_zero (reg : LogRegular Z T) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioc (0:ℝ) T, ∀ W : ℝ,
      W₀ ≤ W → 1/W ≤ t → octaveScore Z (2^n) (u n) t W = 0 := by
  obtain ⟨B,rate⟩ := tri_rate_bound cuts data ht reg
  refine ⟨max 1 ((B/octaveFloor)^2),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [rate] with n bound
  intro t mem W large fit
  obtain ⟨one,edge⟩ := max_le_iff.mp large
  have hw := zero_lt_one.trans_le one
  refine score_zero hw fit mem.2 ?_
  intro x hx R left
  apply le_of_mul_le_mul_left _ ((Real.sqrt_pos.mpr hw).trans_le left)
  exact (octave_enstrophy _ _ _ _).trans ((bound x hx).trans
    ((div_le_iff₀ octave_floor_pos).mp ((Real.le_sqrt_of_sq_le edge).trans left)))

theorem first_score_obstruction (fail : ¬ LogRegular Z T) (surplus : BurstSurplusRule)
    (rule : OctaveJointRule) (tangent : OctaveTangentRule) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W →
      ∀ᶠ n in atTop, 1 < octaveScore Z (2^n) (u n) (firstObstruction Z) W := by
  obtain ⟨time,last,_⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨W₀,pos,start⟩ := octave_start_scale data time
  refine ⟨W₀,pos,fun W large => ?_⟩
  have hw := pos.trans_le large
  obtain ⟨fit,initial⟩ := start W large
  filter_upwards [obstruction_scale_joint cuts data ht fail surplus hw fit] with n high
  exact lt_of_not_ge fun cap => high.not_ge (octave_score_budget rule tangent (cuts n) data
    hw fit last (initial ((cuts n).shorten last)) cap)

theorem octave_regular_iff (surplus : BurstSurplusRule) (rule : OctaveJointRule)
    (tangent : OctaveTangentRule) :
    LogRegular Z T ↔ ∀ t ∈ Ioc (0:ℝ) T, ∀ B : ℝ, ∃ W : ℝ, B ≤ W ∧ 0 < W ∧ 1/W ≤ t ∧
      ∃ᶠ n in atTop, octaveScore Z (2^n) (u n) t W ≤ 1 := by
  constructor
  · intro reg t mem B
    obtain ⟨W₀,pos,zero⟩ := regular_score_zero cuts data ht reg
    let W := max B (max W₀ (1/t))
    have large : W₀ ≤ W := (le_max_left _ _).trans (le_max_right _ _)
    have hw := pos.trans_le large
    have room : 1/t ≤ W := (le_max_right _ _).trans (le_max_right _ _)
    have fit : 1/W ≤ t := (div_le_iff₀' hw).mpr ((div_le_iff₀ mem.1).mp room)
    refine ⟨W,le_max_left _ _,hw,fit,zero.frequently.mono ?_⟩
    exact fun n h => (h t mem W large fit).trans_le zero_le_one
  intro check
  by_contra fail
  obtain ⟨time,last,_⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨W₀,_,high⟩ := first_score_obstruction cuts data ht fail surplus rule tangent
  obtain ⟨W,large,_,_,often⟩ := check _ ⟨time,last⟩ W₀
  obtain ⟨_,small,big⟩ := (often.and_eventually (high W large)).exists
  exact big.not_ge small

end PeriodicFlow
