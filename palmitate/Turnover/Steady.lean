module

public import Turnover.Model

/-! A scale for comparing transient production with stationary throughput.
An equilibrium here always refers to the aggregate equations. -/

@[expose] public section
noncomputable section
namespace Turnover
open Set

/-- All aggregate stocks and enzyme occupancies are stationary.
The cumulative product counter is free to increase. -/
structure Stationary (x : State) : Prop where
  physical : x.Physical
  donor : x.donor = 5
  b : x.netB = x.B
  c : x.netC = x.C
  l : x.B = x.C
  p : x.C = x.J
  w : x.J = x.removal

theorem cleared_feedback {x : State} (hx : x.Physical) (hh : x.B = x.removal) :
    kB * ki * x.b = growth * x.W * (ki + x.W) := by
  unfold State.B State.removal at hh
  rw [div_mul_eq_mul_div, div_eq_iff (by
    have := hx.W
    unfold ki
    linarith)] at hh
  exact hh

/-- This upper limit uses no donor assumption. It applies at balance
immediately before a donor change as well as after it. -/
theorem balanced_ceiling {x : State} (hx : x.Physical) (hb : x.B = x.removal)
    (hj : x.J = x.removal) : x.W < 2456 ∧ x.J < 1.4736 := by
  have eq := cleared_feedback hx hb
  have hu : x.W < 2456 := by
    by_contra! hle
    have hsq := mul_le_mul_of_nonneg_left hle hx.W
    have ht := hx.b_le
    unfold kB ki growth at eq
    unfold eB at ht
    linarith only [hsq, hle, eq, ht]
  unfold State.removal growth at hj
  exact ⟨hu, by linarith only [hu, hj]⟩

/-- At fixed donor, PlsB occupancy alone confines every stationary rate,
regardless of the remaining donor intensities or lipid compositions. -/
theorem steady_band {x : State} (h : Stationary x) :
    x.W ∈ Ioo 2425 2456 ∧ x.J ∈ Ioo 1.4549 1.4736 := by
  have hx := h.physical
  have hB := h.l.trans (h.p.trans h.w)
  have eq := cleared_feedback hx hB
  have ha : 5000 ≤ x.assocB := by
    unfold State.assocB
    rw [h.donor]
    linarith only [hx.otherB]
  have hb : 5000 * (eB - x.b) - 100 * x.b ≤ growth * x.W :=
    calc
      _ ≤ x.netB := by
        unfold State.netB
        linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx.b_le)]
      _ = _ := h.b.trans (h.l.trans (h.p.trans h.w))
  have hl : 2425 < x.W := by
    by_contra! hle
    have hsq := mul_le_mul_of_nonneg_left hle hx.W
    unfold kB ki growth at eq
    unfold eB growth at hb
    linarith only [hsq, hle, eq, hb]
  obtain ⟨hu, hj'⟩ := balanced_ceiling hx hB h.w
  have hj := h.w
  unfold State.removal growth at hj
  exact ⟨⟨hl,hu⟩, by linarith only [hl, hj], hj'⟩

end Turnover
