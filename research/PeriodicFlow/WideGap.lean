import PeriodicFlow.WideGapLimit

/-! A transfer ratio gap for divergent additive masks whose cube is at
most a constant times the squared cutoff index. In particular n^(2/3)
is now admissible. -/
namespace PeriodicFlow
open Filter

variable {T C : ℝ} {h : ℕ → ℝ} {Z : Spectrum} {u f : ℕ → ℝ → Spectrum}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem wide_gap_obstruction (fail : ¬ LogRegular Z T)
    (gap : ∀ᶠ n in atTop, 1 ≤ h n ∧ h n ^ 3 ≤ C * (n:ℝ)^2)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ n in atTop, c < farWork (2^n) (u n) (h n) T / farDrain (2^n) (u n) T := by
  filter_upwards [(wide_gap_expansion cuts data ht fail gap).eventually
    (lt_mem_nhds hc)] with n high
  exact high.trans_le (sub_le_self _ (div_nonneg (visc_rate_nonneg _ _ _)
    (mul_nonneg (by norm_num) (far_drain_nonneg _ _ ht.le))))

theorem wide_gap_iff (hi : Tendsto h atTop atTop)
    (gap : ∀ᶠ n in atTop, 1 ≤ h n ∧ h n ^ 3 ≤ C * (n:ℝ)^2)
    {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    LogRegular Z T ↔ ∃ᶠ n in atTop,
      farWork (2^n) (u n) (h n) T / farDrain (2^n) (u n) T ≤ c := by
  constructor
  · intro reg
    exact (((wide_gap_regular cuts data ht reg hi).eventually
      (gt_mem_nhds hc)).mono (fun _ small => small.le)).frequently
  · intro often
    by_contra fail
    obtain ⟨_,small,large⟩ :=
      (often.and_eventually (wide_gap_obstruction cuts data ht fail gap h1)).exists
    exact large.not_ge small

theorem two_thirds_iff {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    LogRegular Z T ↔ ∃ᶠ n in atTop,
      farWork (2^n) (u n) ((n:ℝ) ^ ((2:ℝ)/3)) T / farDrain (2^n) (u n) T ≤ c :=
  wide_gap_iff cuts data ht wide_two_thirds_limit wide_two_thirds hc h1

end PeriodicFlow
