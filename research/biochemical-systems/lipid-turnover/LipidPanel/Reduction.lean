import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LipidPanel.Model

/-! # Eliminating the unmeasured remainder

For a fixed calibration, the corrected rows carry exactly the same fit
information as the compositions. A common change of scale turns partial
retention into addition. A complete reset starts a new scale.
-/

namespace LipidPanel
noncomputable section

variable {ι : Type*} {n : ℕ} {a b : ι → ℝ} {k c : ℝ} {x y : Row ι}

/-- Use PE response units for both classes and one scale for the row. -/
private def scaled (a : ι → ℝ) (c : ℝ) (x : Row ι) : Row ι :=
  ⟨fun i => c * (a i * x.pe i), fun i => c * (a i * x.pg i)⟩

/-- Changing the units of a single measurement preserves both bounds. -/
private theorem bounds_iff {p q v m u : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    (p / q * (c * v * m) ≤ c * (p * u) ∧ c * (p * u) ≤ k * (p / q * (c * v * m))) ↔
      (v * m ≤ q * u ∧ q * u ≤ k * (v * m)) := by
  have pos := mul_pos (div_pos hp hq) hc
  have eq : c * (p * u) = (p / q * c) * (q * u) := by field_simp
  rw [eq, mul_assoc c v m, ← mul_assoc (p / q) c, mul_left_comm k (p / q * c),
    mul_le_mul_iff_right₀ pos, mul_le_mul_iff_right₀ pos]

section Forward
variable [Fintype ι]

/-- At positive survival, divide the old scale by survival. At zero
survival the two new rows coincide, so we can restart at unit scale. -/
private theorem scale_step (ha : ∀ i, 0 < a i) (hc : 0 < c) (step : Step x y) :
    ∃ d : ℝ, 0 < d ∧ AddOrReset (scaled a c x) (scaled a d y) := by
  obtain ⟨s, z, hs, hz, _, eq⟩ := step
  rcases hs.eq_or_lt with h | h
  · refine ⟨1, one_pos, Or.inr fun i => ?_⟩
    simp only [scaled, (eq i).1, (eq i).2, ← h, zero_mul]
  · refine ⟨c / s, div_pos hc h, Or.inl fun i => ?_⟩
    have delta (u : ℝ) :
        c / s * (a i * (s * u + z i)) - c * (a i * u) = c / s * (a i * z i) := by
      field_simp
      ring
    simp only [scaled, (eq i).1, (eq i).2]
    rw [← sub_nonneg, delta, delta]
    exact ⟨mul_nonneg (div_pos hc h).le (mul_nonneg (ha i).le (hz i)), rfl⟩

/-- Choose the scales successively, starting with one. -/
private theorem scales {X : ℕ → Row ι} (ha : ∀ i, 0 < a i)
    (step : ∀ t, t < n → Step (X t) (X (t+1))) :
    ∃ c : ℕ → ℝ, (∀ t, 0 < c t) ∧
      ∀ t, t < n → AddOrReset (scaled a (c t) (X t)) (scaled a (c (t+1)) (X (t+1))) := by
  have next (t : ℕ) (u : {r : ℝ // 0 < r}) :
      ∃ v : {r : ℝ // 0 < r}, t < n →
        AddOrReset (scaled a u (X t)) (scaled a v (X (t+1))) := by
    by_cases ht : t < n
    · obtain ⟨d, hd, h⟩ := scale_step ha u.property (step t ht)
      exact ⟨⟨d, hd⟩, fun _ => h⟩
    · exact ⟨u, fun h => (ht h).elim⟩
  choose f hf using next
  let c : ℕ → {r : ℝ // 0 < r} := Nat.rec (motive := fun _ => {r : ℝ // 0 < r}) ⟨1, one_pos⟩ f
  exact ⟨fun t => (c t).val, fun t => (c t).property, fun t => hf t (c t)⟩

private theorem to_reduced {m : ℕ → Row ι} (h : Fits n k a b m) :
    Reduced n k (fun i => a i / b i) m := by
  obtain ⟨hk, ha, hb, X, read, step⟩ := h
  obtain ⟨c, hc, move⟩ := scales ha step
  refine ⟨hk, fun i => div_pos (ha i) (hb i), fun t => scaled a (c t) (X t), ?_, move⟩
  intro t ht
  obtain ⟨hx, v, w, hv, hw, seen⟩ := read t ht
  refine ⟨fun i => ⟨mul_pos (hc t) (mul_pos (ha i) (hx.1 i).1),
    mul_pos (hc t) (mul_pos (ha i) (hx.1 i).2)⟩,
    c t * v, c t * w, mul_pos (hc t) hv, mul_pos (hc t) hw, fun i => ⟨?_, ?_⟩⟩
  · simpa only [div_self (ha i).ne', one_mul, scaled] using
      (bounds_iff (ha i) (ha i) (hc t)).mpr (seen i).1
  · exact (bounds_iff (ha i) (hb i) (hc t)).mpr (seen i).2

end Forward

/-- Undo the fixed PE gains in both classes before choosing a total. -/
private def amounts (a : ι → ℝ) (x : Row ι) : Row ι :=
  ⟨fun i => x.pe i / a i, fun i => x.pg i / a i⟩

private theorem amounts_pos (ha : ∀ i, 0 < a i) (hx : Positive x) :
    Positive (amounts a x) :=
  fun i => ⟨div_pos (hx i).1 (ha i), div_pos (hx i).2 (ha i)⟩

private theorem amounts_step (ha : ∀ i, 0 < a i) (h : AddOrReset x y) :
    AddOrReset (amounts a x) (amounts a y) := by
  rcases h with add | reset
  · refine Or.inl fun i => ⟨div_le_div_of_nonneg_right (add i).1 (ha i).le, ?_⟩
    simp only [amounts, ← sub_div, (add i).2]
  · exact Or.inr fun i => by simp only [amounts, reset i]

variable [Fintype ι]

/-- The extra unit leaves room for background in each class, even with
no observed features. The two classes use the same total. -/
private def total (x : Row ι) : ℝ := 1 + (∑ i, x.pe i) + (∑ i, x.pg i)

private def shares (x : Row ι) : Row ι :=
  ⟨fun i => x.pe i / total x, fun i => x.pg i / total x⟩

private theorem normalize (hx : Positive x) : 0 < total x ∧ Composition (shares x) := by
  have pe : 0 ≤ ∑ i, x.pe i := Finset.sum_nonneg fun i _ => (hx i).1.le
  have pg : 0 ≤ ∑ i, x.pg i := Finset.sum_nonneg fun i _ => (hx i).2.le
  have pos : 0 < total x := by unfold total; linarith only [pe, pg]
  refine ⟨pos, fun i => ⟨div_pos (hx i).1 pos, div_pos (hx i).2 pos⟩, ?_, ?_⟩
  all_goals
    simp only [shares, ← Finset.sum_div, div_le_one pos]
    unfold total
    linarith only [pe, pg]

/-- On an additive step the total grows by twice the incoming measured
amount. On a reset the entire new composition is common. -/
private theorem normalize_step (hx : Positive x) (hy : Positive y) (h : AddOrReset x y) :
    Step (shares x) (shares y) := by
  have tx := (normalize hx).1
  obtain ⟨ty, pos, pe, _⟩ := normalize hy
  rcases h with add | reset
  · refine ⟨total x / total y, fun i => (y.pe i - x.pe i) / total y,
      (div_pos tx ty).le, fun i => div_nonneg (sub_nonneg.mpr (add i).1) ty.le, ?_, ?_⟩
    · have pg : (∑ i, x.pg i) ≤ ∑ i, y.pg i := by
        apply Finset.sum_le_sum
        intro i _
        linarith only [(add i).1, (add i).2]
      rw [← Finset.sum_div, ← add_div, div_le_one ty, Finset.sum_sub_distrib]
      unfold total
      linarith only [pg]
    · intro i
      have cancel (u : ℝ) : total x / total y * (u / total x) = u / total y := by
        field_simp
      simp only [shares, cancel, ← add_div]
      constructor
      · rw [add_sub_cancel]
      · rw [(add i).2, add_sub_cancel]
  · refine ⟨0, (shares y).pe, le_rfl, fun i => (pos i).1.le, by simpa using pe, fun i => ?_⟩
    simp only [shares, reset i, zero_mul, zero_add, and_self]

/-- The measured panel fits exactly when a corrected trace exists.
Only the within-feature ratios of the fixed gains enter the reduced test.
No observed panel total or positive lower bound on survival is required. -/
theorem fits_iff_reduced {m : ℕ → Row ι} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Fits n k a b m ↔ Reduced n k (fun i => a i / b i) m := by
  refine ⟨to_reduced, ?_⟩
  rintro ⟨hk, _, X, read, step⟩
  refine ⟨hk, ha, hb, fun t => shares (amounts a (X t)), ?_, ?_⟩
  · intro t ht
    obtain ⟨hx, v, w, hv, hw, seen⟩ := read t ht
    obtain ⟨pos, comp⟩ := normalize (amounts_pos ha hx)
    let T := total (amounts a (X t))
    refine ⟨comp, v / T, w / T, div_pos hv pos, div_pos hw pos, fun i => ⟨?_, ?_⟩⟩
    · apply (bounds_iff (ha i) (ha i) pos).mp
      simp only [shares, T, div_self (ha i).ne', one_mul,
        mul_left_comm (total _) (a i), mul_div_cancel₀ _ pos.ne']
      simpa only [amounts, mul_div_cancel₀ _ (ha i).ne'] using (seen i).1
    · apply (bounds_iff (ha i) (hb i) pos).mp
      simp only [shares, T, mul_left_comm (total _) (a i), mul_div_cancel₀ _ pos.ne']
      simpa only [amounts, mul_div_cancel₀ _ (ha i).ne'] using (seen i).2
  · intro t ht
    exact normalize_step (amounts_pos ha (read t ht.le).1)
      (amounts_pos ha (read _ ht).1) (amounts_step ha (step t ht))

end
end LipidPanel
