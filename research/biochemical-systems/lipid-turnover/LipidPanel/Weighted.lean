import LipidPanel.Adjusted
import LipidPanel.FlexPlan

/-! # Integer witnesses with two error allowances

The allowances are in parts per ten thousand. Each channel has its own
interval before normalization. The corrected trace must fit one choice
of signals in those intervals with no further error.
-/

namespace LipidPanel.FlexPlan

variable (s : FlexPlan) (m : ℕ → Integers) (a : Fin 10 → ℕ)

/-- Column 1 receives allowance D in both classes. All other columns
receive E. As in the uniform test, β t applies to the step ending at t. -/
def weighted (n E D : ℕ) : Bool :=
  decide (0 < s.d) &&
  ((List.finRange 10).all fun i => decide (0 < a i)) &&
  ((List.range (n+1)).all fun t =>
    (decide (0 < s.v t) && decide (0 < s.w t)) &&
    (List.finRange 10).all fun i =>
      let e := if i = 1 then D else E
      let L := 10000 - e
      let U := 10000 + e
      (decide (0 < (m t).pe i) && decide (0 < (m t).pg i)) &&
      (decide (L * s.v t * (m t).pe i ≤ s.p t i) &&
        decide (s.p t i ≤ U * s.v t * (m t).pe i)) &&
      (decide (L * (a i * s.w t) * (m t).pg i ≤ s.q t i) &&
        decide (s.q t i ≤ U * (a i * s.w t) * (m t).pg i))) &&
  (List.range n).all fun t =>
    decide (0 < s.β (t+1)) &&
    (List.finRange 10).all fun i =>
      decide (s.p t i ≤ s.p (t+1) i) && decide (s.q t i ≤ s.q (t+1) i) &&
      decide (s.d * (s.p (t+1) i - s.p t i) = s.β (t+1) * (s.q (t+1) i - s.q t i))

/-- Dividing the witness by its scale recovers an adjusted signal. -/
private theorem cell {e v x p : ℕ} (he : e < 10000) (hv : 0 < v) (hx : 0 < x)
    (bounds : (10000 - e) * v * x ≤ p ∧ p ≤ (10000 + e) * v * x) :
    0 < (p : ℝ) ∧ (1 - (e : ℝ) / 10000) * x ≤ (p : ℝ) / (10000 * v) ∧
      (p : ℝ) / (10000 * v) ≤ (1 + (e : ℝ) / 10000) * x := by
  have pos : 0 < (10000 : ℝ) * v := mul_pos (by norm_num) (Nat.cast_pos.mpr hv)
  have lo := (Nat.cast_le (α := ℝ)).mpr bounds.1
  have hi := (Nat.cast_le (α := ℝ)).mpr bounds.2
  norm_num [Nat.cast_sub he.le] at lo hi
  refine ⟨Nat.cast_pos.mpr ((Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt he) hv) hx).trans_le
    bounds.1), (le_div_iff₀ pos).mpr ?_, (div_le_iff₀ pos).mpr ?_⟩
  · linarith only [lo]
  · linarith only [hi]

/-- Passing all weighted checks gives a fit with separate retention
fractions and the stated signal tolerances. -/
theorem mixed {n E D : ℕ} (hE : E < 10000) (hD : D < 10000)
    (pass : s.weighted m a n E D = true) :
    MixedFlex n ((E : ℝ) / 10000) ((D : ℝ) / 10000) (Plan.gains a id)
      (fun _ => 1) (Plan.takeRows m id) := by
  simp only [weighted, List.all_eq_true, List.mem_range, List.mem_finRange, forall_const,
    Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨hd, ha⟩, obs⟩, step⟩ := pass
  let x (t : ℕ) : Row (Fin 10) := ⟨fun i => (s.p t i : ℝ), fun i => (s.q t i : ℝ)⟩
  let u (t : ℕ) : Row (Fin 10) :=
    ⟨fun i => (s.p t i : ℝ) / (10000 * s.v t),
     fun i => (s.q t i : ℝ) / (10000 * ((a i * s.w t : ℕ) : ℝ))⟩
  have row (t : ℕ) (ht : t ≤ n) : Positive (x t) ∧
      Adjusted ((E : ℝ) / 10000) ((D : ℝ) / 10000) (Plan.takeRows m id t) (u t) := by
    obtain ⟨⟨hv, hw⟩, read⟩ := obs t (Nat.lt_succ_of_le ht)
    rw [Positive, Adjusted, ← forall_and]
    intro i
    let e := if i = 1 then D else E
    have he : e < 10000 := by unfold e; split <;> assumption
    have eq : allowance ((E : ℝ) / 10000) ((D : ℝ) / 10000) i = (e : ℝ) / 10000 := by
      unfold allowance e
      split <;> rfl
    rw [eq]
    obtain ⟨⟨⟨pe, pg⟩, p⟩, q⟩ := read i
    have hp := cell he hv pe p
    have hq := cell he (Nat.mul_pos (ha i) hw) pg q
    exact ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩
  have gains (i : Fin 10) : 0 < (a i : ℝ) := Nat.cast_pos.mpr (ha i)
  refine ⟨u, fun t ht => (row t ht).2, flex_fits_of_reduced gains (fun _ => one_pos) ?_⟩
  simp only [div_one]
  refine ⟨le_rfl, gains, x, ?_, ?_⟩
  · intro t ht
    obtain ⟨hv, hw⟩ := (obs t (Nat.lt_succ_of_le ht)).1
    have vp : 0 < (10000 : ℝ) * s.v t := mul_pos (by norm_num) (Nat.cast_pos.mpr hv)
    have wp : 0 < (10000 : ℝ) * s.w t := mul_pos (by norm_num) (Nat.cast_pos.mpr hw)
    refine ⟨(row t ht).1, (10000 : ℝ) * s.v t, (10000 : ℝ) * s.w t, vp, wp, ?_⟩
    intro i
    have pe : 10000 * (s.v t : ℝ) * (u t).pe i = (x t).pe i :=
      mul_div_cancel₀ _ vp.ne'
    have pg : (a i : ℝ) * (10000 * s.w t * (u t).pg i) = (x t).pg i := by
      simp only [u, x, Nat.cast_mul]
      rw [← mul_assoc, mul_left_comm (a i : ℝ) 10000]
      exact mul_div_cancel₀ _ (mul_pos (by norm_num) (mul_pos (gains i) (Nat.cast_pos.mpr hw))).ne'
    simp only [Plan.gains, id, pe, pg, one_mul, le_refl, and_self]
  · intro t ht
    obtain ⟨hb, check⟩ := step t ht
    have dp : 0 < (s.d : ℝ) := Nat.cast_pos.mpr hd
    refine ⟨(s.β (t+1) : ℝ) / s.d, div_pos (Nat.cast_pos.mpr hb) dp, ?_⟩
    intro i
    obtain ⟨⟨hp, hq⟩, eq⟩ := check i
    have realEq := congrArg (fun r : ℕ => (r : ℝ)) eq
    simp only [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub hq] at realEq
    refine ⟨Nat.cast_le.mpr hp, ?_⟩
    unfold x
    rw [div_mul_eq_mul_div, ← realEq, mul_div_cancel_left₀ _ dp.ne']

end LipidPanel.FlexPlan
