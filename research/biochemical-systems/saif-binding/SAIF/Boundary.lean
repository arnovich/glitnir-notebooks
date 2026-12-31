import SAIF.Anchors
import SAIF.LargeLoad

/-! # The safety boundary for every real switch time -/

namespace SAIF
open Set

variable {τ σ L : ℝ} {X : ℝ → State}

theorem critical_load (hτ : τ ∈ Icc (14:ℝ) 87) :
    ∃! c, c ∈ Ioo (3435/10000:ℝ) (3468/10000) ∧ CriticalCapacity τ c := by
  refine unique_threshold hτ (by norm_num) (by norm_num) (by norm_num)
    (early_order hτ) (safe_all hτ) (failure_all hτ) (small_window hτ) ?_
  intro L hL X hX
  simpa only [show (0.56:ℝ) = 56/100 by norm_num, show (1.8:ℝ) = 9/5 by norm_num]
    using large_load hτ (by linarith : 0.36 ≤ L) hX

/-- Only the restriction of this function to the closed interval [14,87]
has significance. It is the last safe capacity for the entire loaded phase. -/
noncomputable def boundary (τ : ℝ) : ℝ := by
  classical
  exact if h : τ ∈ Icc (14:ℝ) 87 then (critical_load h).exists.choose else 0

theorem boundary_spec (hτ : τ ∈ Icc (14:ℝ) 87) :
    boundary τ ∈ Ioo (3435/10000:ℝ) (3468/10000) ∧ CriticalCapacity τ (boundary τ) := by
  rw [boundary, dite_eq_left hτ]
  exact (critical_load hτ).exists.choose_spec

theorem boundary_range (hτ : τ ∈ Icc (14:ℝ) 87) :
    boundary τ ∈ Icc (33/100:ℝ) (36/100) := by
  obtain ⟨hl,hu⟩ := (boundary_spec hτ).1
  constructor <;> linarith

theorem safe_iff (hτ : τ ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L) (hx : LoadBounds τ L X) :
    (∀ t ∈ Icc τ 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ L ≤ boundary τ := by
  obtain ⟨low,eq,high⟩ := (boundary_spec hτ).2 L hL X hx
  constructor
  · intro h
    by_contra! gt
    obtain ⟨t,ht,below⟩ := high gt
    exact below.not_ge (h t ⟨ht.1, by linarith [ht.2,hτ.2]⟩).1
  · intro h
    rcases h.lt_or_eq with lt | same
    · exact fun t ht => Ioo_subset_Icc_self (low lt t ht)
    · exact (eq same).1

/-- The same criterion applies if tracking is required from time three. -/
theorem from_three (hτ : τ ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L) (hx : LoadBounds τ L X) :
    (∀ t ∈ Icc (3:ℝ) 100, X t 1 ∈ Icc (9/5:ℝ) (11/5)) ↔ L ≤ boundary τ := by
  rw [← safe_iff hτ hL hx]
  constructor
  · intro h t ht
    exact h t ⟨by linarith [hτ.1,ht.1],ht.2⟩
  · intro h t ht
    rcases le_total τ t with loaded | before
    · exact h t ⟨loaded,ht.2⟩
    rcases le_total t 14 with early | waiting
    · have H := (Tube.Sharp.from_start hτ hx).1 t ⟨ht.1,early⟩
      exact ⟨H.1.le,by linarith [H.2]⟩
    have stay := Tube.hold (q := Tube.waiting) Tube.waitFixed hx.run.left
      (by norm_num : (0:ℝ) ≤ 14) (by linarith [hτ.2]) (entry_waits hτ hx)
    have H := (stay t ⟨waiting,before⟩).1
    norm_num [Tube.mid_milli] at H
    constructor <;> linarith [H.1,H.2]

theorem left_strict (hτ : τ ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L)
    (h : Above τ L) : L < boundary τ := by
  obtain ⟨X,hx⟩ := load_exists τ L hτ hL
  obtain ⟨_,eq,high⟩ := (boundary_spec hτ).2 L hL X hx
  rcases lt_trichotomy L (boundary τ) with lt | same | gt
  · exact lt
  · obtain ⟨t,ht,hit⟩ := (eq same).2
    have H := h X hx (t-τ) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [add_sub_cancel, hit] at H
    exact (lt_irrefl _ H).elim
  · obtain ⟨t,ht,hit⟩ := high gt
    have H := h X hx (t-τ) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [add_sub_cancel] at H
    exact (hit.not_ge H.le).elim

theorem right_strict (hτ : τ ∈ Icc (14:ℝ) 87) (hL : 0 ≤ L)
    (h : Below τ L) : boundary τ < L := by
  obtain ⟨X,hx⟩ := load_exists τ L hτ hL
  obtain ⟨s,hs,low⟩ := h X hx
  by_contra! le
  exact low.not_ge ((safe_iff hτ hL hx).mpr le (τ+s)
    ⟨by linarith [hs.1],by linarith [hs.2,hτ.2]⟩).1

theorem endpoint_brackets :
    boundary 14 ∈ Ioo (3467/10000:ℝ) (3468/10000) ∧
    boundary 87 ∈ Ioo (3435/10000:ℝ) (3436/10000) :=
  ⟨⟨left_strict (by constructor <;> norm_num) (by norm_num) early_safe,
    (boundary_spec (τ := 14) (by constructor <;> norm_num)).1.2⟩,
   ⟨(boundary_spec (τ := 87) (by constructor <;> norm_num)).1.1,
     right_strict (by constructor <;> norm_num) (by norm_num) late_failure⟩⟩

end SAIF
