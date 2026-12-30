import PeriodicFlow.CarrierEndpoint

/-! At the square-root gap the zero-error shortfall, even just along a
subsequence, is equivalent to smooth continuation through the time horizon. -/
namespace PeriodicFlow
open Filter Set

variable {T : ℝ} {Z : Spectrum} {u f : ℕ → ℝ → Spectrum}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem carrier_regular (reg : LogRegular Z T) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      farWork (2^n) (u n) (Real.sqrt n) t ≤ (1-1/100)*farDrain (2^n) (u n) t := by
  obtain ⟨B,hB⟩ := early_gap_regular cuts data ht reg
  filter_upwards [hB,tendsto_natCast_atTop_atTop.eventually_gt_atTop (B^2)] with n bound wide
  have pos := lt_of_le_of_lt (sq_nonneg _) wide
  have cmp : B ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt wide.le
    rw [Real.sqrt_sq_eq_abs] at this
    exact (le_abs_self B).trans this
  intro t mem
  apply carrier_cap (cuts n) data mem (Real.sqrt_pos.mpr pos)
  intro r hr
  have hrT : r ∈ Icc (0:ℝ) T := ⟨hr.1,hr.2.trans mem.2⟩
  exact (carrier_size (cuts n) hrT _).trans ((bound r hrT).trans
    (by linarith only [cmp,Real.sqrt_nonneg (n:ℝ)]))

theorem carrier_shortfall_iff :
    LogRegular Z T ↔ ∃ᶠ n : ℕ in atTop,
      farWork (2^n) (u n) (Real.sqrt n) T ≤ (1-1/100)*farDrain (2^n) (u n) T := by
  constructor
  · intro reg
    exact ((carrier_regular cuts data ht reg).mono
      fun _ ok => ok T (right_mem_Icc.mpr ht.le)).frequently
  intro small
  by_contra fail
  obtain ⟨n,lo,hi⟩ := (small.and_eventually
    (reverse_obstruction cuts data ht fail (δ := 1/100) (by norm_num) 1 0)).exists
  have big := hi (Real.sqrt n) (Real.sqrt_nonneg _) (by
    rw [Real.sq_sqrt (by positivity),one_mul])
  rw [reverse_split (cuts n) ht.le (Real.sqrt n)] at lo
  linarith only [lo,big]

end PeriodicFlow
