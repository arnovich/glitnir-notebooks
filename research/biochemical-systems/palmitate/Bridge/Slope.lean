module

public import Bridge.Backlog

/-! A bound on accumulation of LPA as a function of existing PL.
The constants are sufficient conditions on a rational upper bound f
for PlsB turnover per occupied enzyme and a chosen slope a. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species

def Active (x : X) (i : Fin 4) := ∀ j, levelQ x j ≤ levelQ x i

structure Slope (f a : ℝ) : Prop where
  range : -0.5 ≤ a ∧ a ≤ 0.5
  s₀ : (0.87119 - a) * f * 1.13 ≤ (0.6 + a) * 9.92
  s₁ : (0.80819 - a) * f * 1.13 ≤ (0.52881 + a) * 9.92
  s₂ : (0.80819 - a) * f ≤ 6.3
  u₀ : (1.4 - a) * f * 1.13 ≤ 1.4 * 9.92
  u₁ : (1.4 - a) * f * 1.13 ≤ 1.4 * 9.92 + a * 20.11
  u₂ : (1.274 - a) * f * 1.13 ≤ 1.25762 * 9.92
  u₃ : (1.274 - a) * f * 1.13 ≤ 1.25762 * 9.92 + (a - 0.14238) * 20.11
  u₄ : (1.274 - a) * f ≤ 12.6

variable {x : X} {i : Fin 4} {f a : ℝ}

theorem Feasible.L_bounds (h : Feasible x) (hi : Active x i) :
    Lu x ≤ levelQ x i / 1.4 ∧
    Ls x + Lu x ≤ 1.379 * levelQ x i + 20 ∧
    Ls x ≤ levelQ x i + 20 := by
  have hs : waiting x ≤ levelQ x i := hi 0
  have hu : 1.4 * Lu x ≤ levelQ x i := hi 2
  have hl := Lu_nonneg h.pos
  have hr : 0.3998 ≤ rho := by norm_num [rho, ratio]
  have hw := h.branch_bounds.1
  unfold waiting at hs
  have he := mul_le_mul_of_nonneg_right hr hl
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> linarith only [hs, hu, hl, hw, he]

theorem Feasible.large_s (h : Feasible x) (hi : Active x i)
    (hq : 95 ≤ levelQ x i) (hs : levelQ x i ≤ waiting x + 0.031) :
    12 ≤ Ls x := by
  have hr : rho ≤ 0.4 := by norm_num [rho, ratio]
  have hu : 1.4 * Lu x ≤ levelQ x i := hi 2
  have he := mul_le_mul_of_nonneg_right hr (Lu_nonneg h.pos)
  unfold waiting at hs
  linarith only [hq, hs, hu, he, h.branch_bounds.2]

theorem large_u (hq : 95 ≤ levelQ x i)
    (hu : levelQ x i ≤ 1.4 * Lu x + 0.057) :
    12 ≤ Lu x := by
  linarith only [hq, hu]

theorem Feasible.Cs_floor (h : Feasible x) (hs : 12 ≤ Ls x) :
    9.92 * (warm x).c ≤ Cs x :=
  (mul_le_mul_of_nonneg_right (by norm_num [kC, km]) h.physical.c).trans
    (Cs_lower h.pos 0 0 (by norm_num) hs)

theorem Feasible.Cu_floor (h : Feasible x) (hs : 12 ≤ Lu x) :
    9.92 * (warm x).c ≤ Cu x :=
  (mul_le_mul_of_nonneg_right (by norm_num [kC, km]) h.physical.c).trans
    (Cu_lower h.pos 0 0 (by norm_num) hs)

theorem Feasible.Cs_cap (h : Feasible x) : Cs x ≤ 20.11 * (warm x).c :=
  (Cs_upper h.pos 0 0).trans (mul_le_mul_of_nonneg_right (by norm_num [kC]) h.physical.c)

theorem Feasible.Bu_cap (h : Feasible x) (hf : feedback x ≤ f) :
    Bu x ≤ f * boundBu x :=
  mul_le_mul_of_nonneg_right hf (add_nonneg (h.pos _) (h.pos _))

theorem Feasible.falling (h : Feasible x) (hf : feedback x ≤ f)
    (hl : lag x ≤ 0) : Bu x ≤ f * 1.13 * (warm x).c := by
  rw [mul_assoc]
  exact (h.Bu_cap hf).trans
    (mul_le_mul_of_nonneg_left (sub_nonpos.mp hl) ((feedback_nonnegative h.pos).trans hf))

theorem Feasible.rising (h : Feasible x) (hf : feedback x ≤ f)
    (hl : 0 ≤ lag x) {b k : ℝ} (hb : 0 ≤ b) (hk : b * f ≤ k) :
    b * Bu x ≤ b * f * 1.13 * (warm x).c + k * lag x := by
  have hm := mul_le_mul_of_nonneg_right hk hl
  unfold lag at hm ⊢
  linarith only [hm, mul_le_mul_of_nonneg_left (h.Bu_cap hf) hb]

theorem Feasible.both (h : Feasible x) {b p q : ℝ}
    (h₁ : b ≤ p) (h₂ : b ≤ p + q * 20.11) :
    b * (warm x).c ≤ p * (warm x).c + q * Cs x := by
  rcases le_total 0 q with hp | hn
  · exact (mul_le_mul_of_nonneg_right h₁ h.physical.c).trans
      (le_add_of_nonneg_right (mul_nonneg hp (Cs_nonneg h.pos)))
  · linarith only [mul_le_mul_of_nonneg_right h₂ h.physical.c,
      mul_le_mul_of_nonpos_left h.Cs_cap hn]

theorem Slope.rate (ha : Slope f a) (h : Feasible x) (hf : feedback x ≤ f)
    (hi : Active x i) (hq : 95 ≤ levelQ x i) :
    rateQ x i ≤ a * through x := by
  obtain ⟨lo,up⟩ := ha.range
  have hl := h.lag_upper
  have hs := hi 0
  have ht := hi 1
  have hu := hi 2
  have hv := hi 3
  unfold through
  fin_cases i
  · change waitingRate x ≤ _
    change waiting x + 0.063 * lag x ≤ waiting x at ht
    have hc := h.Cs_floor (h.large_s hi hq (by change waiting x ≤ _; linarith only))
    have hb := h.falling hf (by linarith only [ht])
    linarith only [h.waiting_rate, Cu_nonneg h.pos,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 0.87119 - a by linarith only [up]),
      mul_le_mul_of_nonneg_right ha.s₀ h.physical.c,
      mul_le_mul_of_nonneg_left hc (show 0 ≤ 0.6 + a by linarith only [lo])]
  · change waitingRate x + 0.063 * lagRate x ≤ _
    change waiting x ≤ waiting x + 0.063 * lag x at hs
    have hc := h.Cs_floor (h.large_s hi hq
      (by change waiting x + 0.063 * lag x ≤ _; linarith only [hl]))
    have hl' : 0 ≤ lag x := by linarith only [hs]
    linarith only [h.waiting_rate, h.lag_rate hl',
      h.rising hf hl' (by linarith only [up]) ha.s₂,
      mul_le_mul_of_nonneg_right ha.s₁ h.physical.c,
      mul_le_mul_of_nonneg_left hc (show 0 ≤ 0.52881 + a by linarith only [lo])]
  · change 1.4 * (Bu x - Cu x) ≤ _
    change 1.4 * Lu x + 0.126 * lag x ≤ 1.4 * Lu x at hv
    have hc := h.Cu_floor (large_u hq (by change 1.4 * Lu x ≤ _; linarith only))
    have hb := h.falling hf (by linarith only [hv])
    linarith only [hc, h.both ha.u₀ ha.u₁,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 1.4 - a by linarith only [up])]
  · change 1.4 * (Bu x - Cu x) + 0.126 * lagRate x ≤ _
    change 1.4 * Lu x ≤ 1.4 * Lu x + 0.126 * lag x at hu
    have hc := h.Cu_floor (large_u hq
      (by change 1.4 * Lu x + 0.126 * lag x ≤ _; linarith only [hl]))
    have hl' : 0 ≤ lag x := by linarith only [hu]
    linarith only [hc, h.both ha.u₂ ha.u₃, h.lag_rate hl',
      h.rising hf hl' (by linarith only [up]) ha.u₄]

end Bridge
