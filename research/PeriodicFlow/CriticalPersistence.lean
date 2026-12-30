import PeriodicFlow.CriticalWindow
import PeriodicFlow.TerminalMeasure

/-! Any nonvanishing terminal correction forces critical-band mass on
at least half of a backward interval at infinitely many cutoffs. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

private theorem terminal_floor {P ε x y w : ℝ} (pos : 0 < P) (he : 0 < ε)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (high : ε ≤ x / (2*P))
    (short : w ≤ P⁻¹) (rise : x ≤ (1 + 1000*w*x)*y) :
    2*ε / (1 + 2000*ε) * P ≤ y := by
  have cmp : x ≤ (1 + 1000*P⁻¹*x)*y := by
    refine rise.trans ?_
    gcongr
  rw [le_div_iff₀ (by positivity)] at high
  refine le_trans ?_ ((div_le_iff₀' (by positivity : 0 < 1 + 1000*P⁻¹*x)).mpr cmp)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have eq : 2*ε*P*(1+1000*P⁻¹*x) = 2*ε*P + 2000*ε*x := by field_simp; ring
  linarith only [eq,high]

/-- Once the two tails are small the middle term must be proportional
to the drain. The term may be any upper bound on the remaining modes. -/
theorem persistent_band_cost {P a b c M I d p : ℝ} (hp : 0 < P) (hb : 0 < b)
    (edges : a^2*M^2 + 1/b^2 ≤ c/2) (low : c * P ≤ d) (cap : p ≤ 2*P^3)
    (split : d ≤ (a * Real.sqrt P)^2 * M^2 + I + p / ((2*b)*P)^2) :
    c/2 * P ≤ I := by
  have bound := low.trans (split.trans (add_le_add (le_refl _)
    (div_le_div_of_nonneg_right cap (sq_nonneg _))))
  rw [mul_pow a, Real.sq_sqrt hp.le] at bound
  have tail : 2*P^3 / ((2*b)*P)^2 ≤ 1/b^2 * P := by
    field_simp
    linarith
  linarith only [bound,tail,mul_le_mul_of_nonneg_right edges hp.le]

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

/-- On at least half the terminal interval the lower bound on
enstrophy and the upper bound on palinstrophy hold simultaneously. -/
theorem first_joint_window (rule : CubicBarrier)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      0 < P ∧ P⁻¹ ^ 2 ≤ firstObstruction Z ∧
        P⁻¹ ^ 2 / 2 ≤ volume.real {s : ℝ |
          s ∈ Icc (firstObstruction Z - P⁻¹ ^ 2) (firstObstruction Z) ∧
          c * P ≤ viscRate (2^n) (u n) s ∧ residenceViscosity (2^n) (u n) s ≤ 2*P^3} := by
  obtain ⟨ε,he,often⟩ := first_spikes cuts data ht fail bad
  let c := 2*ε / (1 + 2000*ε)
  have hc : 0 < c := by unfold c; positivity
  have last := (first_obstruction_spec cuts data ht fail).2.1
  refine ⟨c,hc,
    (often.and_eventually (first_window_fits cuts data ht fail)).mono ?_⟩
  rintro n ⟨⟨pos,high⟩,hp,fit,_⟩
  let P := farDrain (2^n) (u n) (firstObstruction Z)
  have cut := (cuts n).shorten last
  refine ⟨pos,fit,(terminal_measure cut pos fit rfl).trans (measureReal_mono ?_ ?_)⟩
  · rintro s ⟨mem,cap⟩
    refine ⟨mem,?_⟩
    have hs := (sub_nonneg.mpr fit).trans mem.1
    have small : Real.sqrt (firstObstruction Z - s) ≤ P⁻¹ := by
      refine Real.sqrt_le_iff.mpr ⟨hp.le,?_⟩
      exact sub_le_comm.mp mem.1
    have floor := terminal_floor pos he (visc_rate_nonneg _ _ _) (visc_rate_nonneg _ _ _)
      high small (terminal_persistence rule cut hs mem.2)
    exact ⟨floor, cap⟩
  · refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (measure_Icc_lt_top (a := firstObstruction Z - P⁻¹ ^ 2) (b := firstObstruction Z)))
    exact fun _ h => h.1

/-- Along one infinite subsequence the band carries a fixed positive
squared critical seminorm for at least half of each terminal window. -/
theorem first_critical_persistence (rule : CubicBarrier)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      0 < P ∧ P⁻¹ ^ 2 ≤ firstObstruction Z ∧
        P⁻¹ ^ 2 / 2 ≤ volume.real {s : ℝ |
          s ∈ Icc (firstObstruction Z - P⁻¹ ^ 2) (firstObstruction Z) ∧
          c ≤ criticalBand (2^n) (a * Real.sqrt P) (b * P) (u n) s} := by
  obtain ⟨c,hc,often⟩ := first_joint_window cuts data ht fail rule bad
  obtain ⟨a,b,ha,hb,edges⟩ := critical_band_edges hc (mass_nonneg Z)
  have last := (first_obstruction_spec cuts data ht fail).2.1
  refine ⟨a,2*b,c/(4*b),ha,by positivity,by positivity,often.mono ?_⟩
  rintro n ⟨pos,fit,many⟩
  let P := farDrain (2^n) (u n) (firstObstruction Z)
  have pos' : 0 < P := pos
  refine ⟨pos,fit,many.trans (measureReal_mono ?_ ?_)⟩
  · rintro s ⟨mem,floor,cap⟩
    refine ⟨mem,?_⟩
    have hs := (sub_nonneg.mpr fit).trans mem.1
    have cost := persistent_band_cost pos hb edges floor cap
      (critical_band_point ((cuts n).shorten last) data hs mem.2 (by positivity) (by positivity))
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ pos'
    unfold P
    linarith only [cost]
  · refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (measure_Icc_lt_top (a := firstObstruction Z - P⁻¹ ^ 2) (b := firstObstruction Z)))
    exact fun _ h => h.1

end PeriodicFlow
