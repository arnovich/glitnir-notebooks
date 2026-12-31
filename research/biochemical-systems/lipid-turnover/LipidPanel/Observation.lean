import LipidPanel.Greedy
import LipidPanel.Reduction

/-! # Error bars, row scales and the exact criterion

The centre of each interval is the tabulated signal. The relative
radius ε is a deterministic stress test applied separately to each
cell. Here we connect this convention to the one-sided factor used
in the arithmetic. -/

namespace LipidPanel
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

variable [Fintype ι] {n : ℕ} {rows : ℕ → Row ι}

theorem Fits.weaken (h : ε ≤ η) (hη : η < 1) (run : Fits n (factor ε) a b rows) :
    Fits n (factor η) a b rows := by
  obtain ⟨one, ha, hb, X, read, step⟩ := run
  have monot := factor_mono h hη
  refine ⟨one.trans monot, ha, hb, X, fun t ht => ?_, step⟩
  obtain ⟨hx, u, v, hu, hv, good⟩ := read t ht
  refine ⟨hx, u, v, hu, hv, fun i => ?_⟩
  obtain ⟨⟨l, r⟩, ⟨l', r'⟩⟩ := good i
  have help {z y : ℝ} (pos : 0 < y) (bound : y ≤ factor ε * z) :
      y ≤ factor η * z := by
    have hz : 0 ≤ z := by
      by_contra! hz
      exact (mul_neg_of_pos_of_neg (zero_lt_one.trans_le one) hz).not_ge (pos.le.trans bound)
    exact bound.trans (mul_le_mul_of_nonneg_right monot hz)
  exact ⟨⟨l, help (mul_pos (ha i) (hx.1 i).1) r⟩, ⟨l', help (mul_pos (hb i) (hx.1 i).2) r'⟩⟩

/-- With unknown gains fixed across rows, the outer search only needs their ratios.
The inner check is the least feasible value at each row. -/
theorem criterion (h : 0 ≤ ε) (he : ε < 1) (hm : ∀ t, t ≤ n → Positive (rows t)) :
    (∃ a b, Fits n (factor ε) a b rows) ↔
      ∃ α, (∀ i, 0 < α i) ∧ ∃ c, Passes n (factor ε) α rows c := by
  constructor
  · rintro ⟨a, b, run⟩
    have r := (fits_iff_reduced run.2.1 run.2.2.1).mp run
    exact ⟨_, r.2.1, r.passes⟩
  · rintro ⟨α, ha, c, hc⟩
    refine ⟨α, fun _ => 1, (fits_iff_reduced ha (fun _ => zero_lt_one)).mpr ?_⟩
    simp only [div_one]
    exact hc.reduced (factor_one h he) ha hm

end
end LipidPanel
