import PeriodicFlow.FanBudget
import PeriodicFlow.FanRate

/-! Removing selected outward transfers from the high, radially separated
part of the signed enstrophy balance. -/
noncomputable section
namespace PeriodicFlow
open Set Filter MeasureTheory
open scoped Classical

variable {n : ℕ} {Z : Spectrum} {u f : ℝ → Spectrum} {T t B c : ℝ}

theorem fan_trim {n : ℕ} {Z : Spectrum} {u f : ℝ → Spectrum} {T t B c : ℝ}
    (rule : FanAbsorbRule) (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hb : 0 ≤ B) (hc : 0 ≤ c) (cap : 4*B*mass Z^2 ≤ c^2)
    (A : RefGrid → RefGrid → Prop) (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    (load : ∀ q, (∑ k ∈ (log_finite ((2:ℝ)^n)).toFinset, fanWeight A k q) ≤ B * frequency q ^ 4) :
    fanAbs (2^n) A (velocity frequency (u t)) ≤ c * residenceViscosity (2^n) u t := by
  have energy : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  exact rule _ B _ _ c (fanAbs_nonneg _ _ _) (rise_viscosity_nonneg _ _ _) hc
    (fan_rate cut data (by positivity) ht A ord load)
    ((mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 4*B)).trans cap)

abbrev Fan := RefGrid → RefGrid → Prop

def fanHigh (n : ℕ) (A : Fan) (k q : RefGrid) : Prop :=
  (Real.sqrt n < frequency q ∧ Real.sqrt n < frequency k - frequency q) ∧ A k q

theorem fan_order (n : ℕ) (A : Fan) (k q : RefGrid) (h : fanHigh n A k q) :
    frequency q ≤ frequency k :=
  sub_nonneg.mp ((Real.sqrt_nonneg _).trans h.1.2.le)

def FanFits (n : ℕ) (B : ℝ) (A : Fan) : Prop :=
  ∀ q, (∑ k ∈ (log_finite ((2:ℝ)^n)).toFinset, fanWeight (fanHigh n A) k q) ≤ B * frequency q ^ 4

/-- The signed work left after removing A, with exactly the original far cut. -/
def fanRest (n : ℕ) (u : ℝ → Spectrum) (A : Fan) (t : ℝ) : ℝ :=
  farFlow (2^n) u (Real.sqrt n) t -
    ∑ k ∈ (log_finite ((2:ℝ)^n)).toFinset, ∑ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
      if fanHigh n A k q then fanWork (velocity frequency (u t)) k q else 0

theorem fan_complement (n : ℕ) (u : ℝ → Spectrum) (A : Fan) (t : ℝ) :
    fanRest n u A t =
      ∑ k ∈ (log_finite ((2:ℝ)^n)).toFinset, ∑ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
        if fanHigh n (fun k q => ¬ A k q) k q then fanWork (velocity frequency (u t)) k q
        else 0 := by
  unfold fanRest farFlow
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : A k q <;> simp [fanHigh, h, fanWork]

theorem fan_loss (rule : FanAbsorbRule) (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hb : 0 ≤ B) (hc : 0 ≤ c) (cap : 4*B*mass Z^2 ≤ c^2)
    {A : Fan} (fit : FanFits n B A) :
    |farFlow (2^n) u (Real.sqrt n) t - fanRest n u A t| ≤ c * residenceViscosity (2^n) u t := by
  rw [fanRest, sub_sub_cancel]
  refine le_trans ?_ (fan_trim rule cut data ht hb hc cap (fanHigh n A) (fan_order n A) fit)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  by_cases h : fanHigh n A k q <;> simp [h]

end PeriodicFlow
