import LipidTiming.Align
import LipidTiming.Cutoff

/-! # A matching calibration

The two relevant rows and features attain the factor cutoff. The
46 other positions after the initial row are strictly inside the
same bounds. They can be checked using whole numbers by enclosing
each scale in an interval of width one. -/

namespace LipidTiming.Palm
noncomputable section

private def rows : ℕ → ℕ
  | 1 => 1000
  | 2 => 1794
  | 3 => 1890
  | 4 => 912
  | _ => 773

private def gains : Fin 10 → ℕ := ![2478, 3193, 1074, 296, 548, 1020, 246, 355, 1021, 380]

private def v (t : ℕ) : ℝ :=
  if t = 5 then 1000 * cutoff^2 * ratio 1 1 / ratio 5 1 else rows t

private def a (i : Fin 10) : ℝ :=
  if i = 1 then 1000 * cutoff * ratio 1 1 else
  if i = 3 then 1000 * ratio 1 3 / cutoff else gains i

private theorem v_box (t : ℕ) : 0 < v t ∧ rows t ≤ v t ∧ v t ≤ (rows t : ℝ)+1 := by
  by_cases e : t = 5
  · subst t
    have low := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.372158) bounds.1.le 2
    have high := pow_le_pow_left₀ cutoff_pos.le bounds.2.le 2
    norm_num [v, rows, ratio, palmA, palmAInts, Integers.read]
    constructor
    · linarith only [low]
    constructor <;> linarith only [low, high]
  · have h : 0 < rows t := by unfold rows; split <;> decide
    simp only [v, ite_eq_right e, Nat.cast_pos, h, le_refl, le_add_iff_nonneg_right,
      zero_le_one, and_self]

private theorem a_box (i : Fin 10) : 0 < a i ∧ gains i ≤ a i ∧ a i ≤ (gains i : ℝ)+1 := by
  by_cases e : i = 1
  · subst i
    norm_num [a, gains, ratio, palmA, palmAInts, Integers.read]
    constructor
    · linarith only [bounds.1]
    constructor <;> linarith only [bounds.1, bounds.2]
  by_cases f : i = 3
  · subst i
    norm_num [a, gains, ratio, palmA, palmAInts, Integers.read]
    constructor
    · exact cutoff_pos
    rw [le_div_iff₀ cutoff_pos, div_le_iff₀ cutoff_pos]
    constructor <;> linarith only [bounds.1, bounds.2]
  · have pos : ∀ j, 0 < gains j := by decide +kernel
    simp only [a, ite_eq_right e, ite_eq_right f, Nat.cast_pos, pos, le_refl, le_add_iff_nonneg_right,
      zero_le_one, and_self]

private def Loose (t : ℕ) (i : Fin 10) : Prop :=
  100 * (rows t + 1) * (palmAInts t).pe i ≤ 137 * gains i * (palmAInts t).pg i ∧
  100 * (gains i + 1) * (palmAInts t).pg i ≤ 137 * rows t * (palmAInts t).pe i

private instance decLoose (t : ℕ) (i : Fin 10) : Decidable (Loose t i) := by
  unfold Loose
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem table :
    ∀ j : Fin 5, ∀ i : Fin 10,
      ((j.val+1 = 1 ∨ j.val+1 = 5) ∧ (i = 1 ∨ i = 3)) ∨ Loose (j.val+1) i := by
  decide +kernel

private theorem corner {t : ℕ} {i : Fin 10}
    (h : (t = 1 ∨ t = 5) ∧ (i = 1 ∨ i = 3)) :
    v t * ratio t i = cutoff * a i ∨ a i = cutoff * (v t * ratio t i) := by
  have hp := ratio_pos (by decide : 1 ≤ 5) 1
  have hq := ratio_pos le_rfl 3
  have hr := ratio_pos le_rfl 1
  have hs := cutoff_pos
  rcases h with ⟨rfl | rfl, rfl | rfl⟩
  · right
    norm_num [v, a, rows]
    ring
  · left
    norm_num [v, a, rows]
    field_simp
  · left
    norm_num [v, a]
    field_simp
  · right
    have H := (eq_div_iff (mul_pos hp hq).ne').mp (show cutoff^4 = contrast from power)
    norm_num [v, a]
    field_simp
    linarith only [H]

private theorem room {t : ℕ} {i : Fin 10} (ht : t ≤ 5) (loose : Loose t i) :
    v t * ratio t i ≤ 1.37 * a i ∧ a i ≤ 1.37 * (v t * ratio t i) := by
  obtain ⟨hpe, hpg⟩ := palmA_pos t ht i
  have h : 100*((rows t : ℝ)+1)*(palmA t).pe i ≤ 137*(gains i : ℝ)*(palmA t).pg i := by
    dsimp only [palmA, Integers.read]
    exact_mod_cast loose.1
  have j : 100*((gains i : ℝ)+1)*(palmA t).pg i ≤ 137*(rows t : ℝ)*(palmA t).pe i := by
    dsimp only [palmA, Integers.read]
    exact_mod_cast loose.2
  rw [ratio, ← mul_div_assoc, div_le_iff₀ hpg, ← mul_div_assoc, le_div_iff₀ hpg]
  constructor
  · linarith only [h, mul_le_mul_of_nonneg_right (v_box t).2.2 hpe.le,
      mul_le_mul_of_nonneg_right (a_box i).2.1 hpg.le]
  · linarith only [j, mul_le_mul_of_nonneg_right (v_box t).2.1 hpe.le,
      mul_le_mul_of_nonneg_right (a_box i).2.2 hpg.le]

private theorem enclosed (t : ℕ) (ht : 0 < t) (ht' : t ≤ 5) (i : Fin 10) :
    v t * ratio t i ≤ cutoff * a i ∧ a i ≤ cutoff * (v t * ratio t i) := by
  have hp := mul_pos (v_box t).1 (ratio_pos ht' i)
  have ha := (a_box i).1
  have k : 1.37 ≤ cutoff := by linarith only [bounds.1]
  have u : 1 ≤ cutoff := by linarith only [k]
  have cell := table ⟨t-1, by omega⟩ i
  simp only [Nat.sub_add_cancel ht] at cell
  rcases cell with h | h
  · have x := le_mul_of_one_le_left hp.le u
    have y := le_mul_of_one_le_left ha.le u
    rcases corner h with eq | eq
    · exact ⟨eq.le, (y.trans eq.ge).trans x⟩
    · exact ⟨(x.trans eq.ge).trans y, eq.le⟩
  · exact ⟨(room ht' h).1.trans (mul_le_mul_of_nonneg_right k ha.le),
      (room ht' h).2.trans (mul_le_mul_of_nonneg_right k hp.le)⟩

theorem sufficient {Q : ℝ} (h : cutoff < Q) : Aligned 5 Q palmA := by
  refine ⟨a, fun _ => 1, v, fun _ => 1, fun i => (a_box i).1, fun _ => one_pos,
    fun t ht ht' => ⟨(v_box t).1, one_pos, fun i => ?_⟩⟩
  obtain ⟨x, y⟩ := enclosed t ht ht' i
  obtain ⟨pe, pg⟩ := palmA_pos t ht' i
  have ha := (a_box i).1
  have X := x.trans_lt (mul_lt_mul_of_pos_right h ha)
  have Y := y.trans_lt (mul_lt_mul_of_pos_right h (mul_pos (v_box t).1 (ratio_pos ht' i)))
  rw [ratio, ← mul_div_assoc, div_lt_iff₀ pg] at X
  rw [ratio, ← mul_div_assoc, ← mul_div_assoc, lt_div_iff₀ pg] at Y
  simp only [one_mul, div_one]
  refine ⟨div_pos (mul_pos (v_box t).1 pe) ha, pg, ?_, ?_⟩
  · rw [div_lt_iff₀ ha]
    linarith only [X]
  · rw [← mul_div_assoc, lt_div_iff₀ ha]
    linarith only [Y]

end
end LipidTiming.Palm
