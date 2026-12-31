import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import LipidTiming.Model

/-! # Error bars and row scales

The centre of each interval is the tabulated signal. The relative
radius ε is a deterministic stress test applied separately to each
cell. Here we connect this convention to the one-sided factor used
in the arithmetic. -/

namespace LipidTiming
noncomputable section

variable {ι : Type*} {a b : ι → ℝ} {m x : Row ι} {ε η : ℝ}

/-- The true signal can differ by at most ε times the displayed
signal. u and v allow independent scale choices for the classes. -/
def Within (ε : ℝ) (a b : ι → ℝ) (m x : Row ι) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ i,
    ((1 - ε) * (u * m.pe i) ≤ a i * x.pe i ∧
       a i * x.pe i ≤ (1 + ε) * (u * m.pe i)) ∧
    ((1 - ε) * (v * m.pg i) ≤ b i * x.pg i ∧
       b i * x.pg i ≤ (1 + ε) * (v * m.pg i))

theorem within_iff (he : ε < 1) :
    Within ε a b m x ↔ Seen (factor ε) a b m x := by
  have h := sub_pos.mpr he
  have change (u p : ℝ) : factor ε * ((1 - ε) * u * p) = (1 + ε) * (u * p) := by
    unfold factor
    field_simp
  constructor
  · rintro ⟨u, v, hu, hv, good⟩
    refine ⟨_, _, mul_pos h hu, mul_pos h hv, fun i => ?_⟩
    rw [change, change, mul_assoc (1 - ε), mul_assoc (1 - ε)]
    exact good i
  · rintro ⟨u, v, hu, hv, good⟩
    refine ⟨_, _, div_pos hu h, div_pos hv h, fun i => ?_⟩
    rw [← change, ← change, ← mul_assoc (1 - ε), ← mul_assoc (1 - ε),
      mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
    exact good i

/-- Removing the common unit within each row preserves the test. -/
theorem rescale_iff {k u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Seen k a b ⟨fun i => u * m.pe i, fun i => v * m.pg i⟩ x ↔ Seen k a b m x := by
  constructor
  · rintro ⟨r, s, hr, hs, good⟩
    refine ⟨_, _, mul_pos hr hu, mul_pos hs hv, fun i => ?_⟩
    rw [mul_assoc r, mul_assoc s]
    exact good i
  · rintro ⟨r, s, hr, hs, good⟩
    refine ⟨_, _, div_pos hr hu, div_pos hs hv, fun i => ?_⟩
    simp only [← mul_assoc (r / u), ← mul_assoc (s / v),
      div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hv.ne']
    exact good i

theorem factor_mono (h : ε ≤ η) (hη : η < 1) : factor ε ≤ factor η := by
  apply (div_le_div_iff₀ (sub_pos.mpr (h.trans_lt hη)) (sub_pos.mpr hη)).mpr
  linarith

theorem factor_one (h : 0 ≤ ε) (he : ε < 1) : 1 ≤ factor ε := by
  apply (le_div_iff₀ (sub_pos.mpr he)).mpr
  linarith

end
end LipidTiming
