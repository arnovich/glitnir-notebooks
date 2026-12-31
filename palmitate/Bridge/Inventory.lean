module

public import Bridge.Progress

/-! Transform the earlier LPA bounds into separate allowances for the
two PA comparisons. At small inventories the supply inequality gives
a tighter allowance than the global cap. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

def allowance (y : ℝ) := 95 + 0.19*y + 280*factor y

theorem allowance_s {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1292) :
    2.251*((allowance t + 20)/(1.19-factor t))-25 ≤ 195 + 0.475*t := by
  have hp : factor t ≤ 0.19 := by
    unfold factor
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ (by linarith only [hp])]
  refine over_interval (fun x =>
    2.251*(allowance x + 20) ≤ (195+0.475*x+25)*(1.19-factor x))
    (by norm_num [allowance, factor]) ?_ hl hu
  intro y hy
  unfold allowance factor
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

theorem allowance_u {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1257) :
    1.667*(allowance t/(1.4+factor t))+33.4 ≤ 152 + 0.238*t := by
  have hp := factor_pos hl
  rw [← le_sub_iff_add_le, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine over_interval (fun x =>
    1.667*allowance x ≤ (152+0.238*x-33.4)*(1.4+factor x))
    (by norm_num [allowance, factor]) ?_ hl hu
  intro y hy
  unfold allowance factor
  apply sub_nonneg.mp
  field_simp
  ring_nf
  linarith only [sq_nonneg (y-7/20),hy,sq_nonneg y]

variable {x : X} {z : ℝ → X} {t : ℝ}

theorem Feasible.stock_le (h : Feasible x) : stock x ≤ Bridge.inventory x := by
  unfold Bridge.inventory
  linarith only [State.L_nonneg _ h.physical, State.P_nonneg _ h.physical]

theorem Feasible.inventory_pos (h : Feasible x) : 0 ≤ inventory x :=
  (stock_nonneg h.pos).trans h.stock_le

theorem factor_le {w y : ℝ} (hw : 0 ≤ w) (hy : w ≤ y) : factor w ≤ factor y := by
  have hp := hw.trans hy
  unfold factor
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hy]

theorem Phase.allowance_bound (hz : Phase 0 8000 z) (h0 : z 0 = start) (ht : t ∈ Icc 0 8000)
    (i : Fin 4) :
    levelQ (z t) i ≤ allowance (inventory (z t)) -
      (0.19-factor (inventory (z t))) * Ls (z t) - factor (inventory (z t)) * Lu (z t) := by
  have h := hz.feasible h0 ht
  obtain ⟨p,hp⟩ := sign_exists (z t)
  have he := (hz.E_bounds h0 ht hp).2
  have hv := (hz.inside h0 ht).supply i p
  have hw := factor_le (stock_nonneg h.pos) h.stock_le
  have hr : reserve (if p then 1 else 0) (z t) ≤ Ls (z t)-Lu (z t)+280 := by
    unfold reserve
    linarith only [he]
  have hl : 0 ≤ Ls (z t)-Lu (z t)+280 := by
    have hu : 1.4*Lu (z t) ≤ 350 := hz.backlog h0 ht 2
    linarith only [hu, Ls_nonneg h.pos]
  have hm := mul_le_mul hr hw (factor_pos (stock_nonneg h.pos)).le hl
  have hi := total_transferred (z t)
  unfold supplyGap at hv
  unfold allowance
  linarith only [hi,hv,hm]

def Allocated (x : X) := ∀ i, levelQ x i ≤ allowance (inventory x) -
  (0.19-factor (inventory x)) * Ls x - factor (inventory x) * Lu x

theorem cost_s_early (h : Feasible x) (hb : Allocated x) (ht : inventory x ≤ 1292) :
    lsCost x ≤ 195 + 0.475*inventory x := by
  let t := inventory x
  let y := (allowance t + 20)/(1.19-factor t)
  have hl := Ls_nonneg h.pos
  have hu := Lu_nonneg h.pos
  have ht₀ := h.inventory_pos
  have hp := factor_pos ht₀
  have hc : factor t ≤ 0.19 := by
    unfold t factor
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht]
  have he : y * (1.19-factor t) = allowance t + 20 :=
    div_mul_cancel₀ _ (by linarith only [hc])
  have hs : Ls x + 0.47 * Lu x + branch x ≤ allowance t -
      (0.19-factor t) * Ls x - factor t * Lu x :=
    (waiting_at hb).resolve_right (not_lt.mpr hu)
  have hp' : 0 ≤ factor t := hp.le
  have ha : (1.19-factor t) * (y-Ls x) ≥ 0.47 * Lu x + branch x + 20 := by
    linarith only [he,hs,mul_nonneg hp' hu]
  have hy : 0 ≤ y-Ls x := by
    by_contra! hneg
    linarith only [ha,h.branch_bounds.1,hu,
      mul_neg_of_pos_of_neg (show 0 < 1.19-factor t by linarith only [hc]) hneg]
  apply le_trans _ (allowance_s ht₀ ht)
  change lsCost x ≤ 2.251*y-25
  unfold lsCost ratio
  linarith only [ha, hy, hl, hu, h.branch_bounds.1, mul_nonneg hp' hy]

theorem cost_u_early (h : Feasible x) (hb : Allocated x) (ht : inventory x ≤ 1257) :
    luCost x ≤ 152 + 0.238 * inventory x := by
  have ht₀ := h.inventory_pos
  have hp := factor_pos ht₀
  have hc : factor (inventory x) ≤ 0.19 := by
    unfold factor
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht]
  have hu : 1.4 * Lu x ≤ allowance (inventory x) -
      (0.19-factor (inventory x)) * Ls x - factor (inventory x) * Lu x := hb 2
  have he : Lu x ≤ allowance (inventory x)/(1.4+factor (inventory x)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu, mul_nonneg (sub_nonneg.mpr hc) (Ls_nonneg h.pos)]
  apply le_trans _ (allowance_u ht₀ ht)
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0 : ℝ) ≤ 1.667)) 33.4)
  unfold luCost rho ratio
  ring_nf
  linarith only [h.branch_bounds.1, Lu_nonneg h.pos, Ls_nonneg h.pos]

theorem Phase.early_costs (hz : Phase 0 8000 z) (h0 : z 0 = start) (ht : t ∈ Icc 0 8000) :
    lsCost (z t) ≤ min 808 (195 + 0.475*inventory (z t)) ∧
    luCost (z t) ≤ min 451 (152 + 0.238*inventory (z t)) := by
  have h := hz.feasible h0 ht
  have hb : Allocated (z t) := hz.allowance_bound h0 ht
  obtain ⟨hs,hu⟩ := cost_350 h (hz.backlog h0 ht)
  refine ⟨le_min hs ?_, le_min hu ?_⟩
  · rcases le_total (inventory (z t)) 1292 with he | he
    · exact cost_s_early h hb he
    · linarith only [hs,he]
  · rcases le_total (inventory (z t)) 1257 with he | he
    · exact cost_u_early h hb he
    · linarith only [hu,he]

end Bridge
