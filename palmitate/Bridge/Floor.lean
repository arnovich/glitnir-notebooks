module

public import Bridge.Backlog
public import Bridge.LPA

/-!
# A lower estimate for supply while lysophosphatidic acid is abundant

The two occupied-enzyme derivatives correct for short binding lags.
The split at ten carbons determines how much weight can be placed on
saturated turnover. If neither class of long-chain donor is plentiful,
free or malonyl ACP supports the upstream part of the estimate.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species

/-- Weighted transfer plus corrections for changes in enzyme occupancy. -/
def floorH (x : X) (p : ℝ) :=
  0.628 * Bs x + 0.408 * Bu x + 0.408 * (warm x).C +
    0.003 * 0.628 * ((warm x).netB - (warm x).B) +
    0.005 * 0.408 * ((warm x).netC - (warm x).C) - 0.021 * p * lagRate x

/-- The lower bound weakens at higher stock because of PlsB inhibition. -/
def floorM (w : ℝ) := if w ≤ 1000 then 1.39 else 1.39 - 0.00046 * (w - 1000)

variable {x : X} {p : ℝ}

theorem floorM_cap (w : ℝ) : floorM w ≤ 1.39 := by
  unfold floorM
  split
  · exact le_rfl
  · linarith

theorem floor_feedback_bounds (h : Feasible x) (hw : stock x ≤ 1343) :
    4.69 ≤ feedback x ∧ feedback x ≤ 9.972 := by
  have hn := stock_nonneg h.pos
  have hd : 0 < ki + stock x := add_pos_of_pos_of_nonneg (by norm_num [ki]) hn
  unfold feedback
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  unfold kB ki
  constructor <;> linarith only [hn, hw]

theorem floor_feedback_scaled (h : Feasible x) (hw : stock x ≤ 1343) :
    floorM (stock x) ≤ 0.628 * 0.45 * (0.997 * feedback x - 0.3) := by
  have hn := stock_nonneg h.pos
  have hd : 0 < ki + stock x := add_pos_of_pos_of_nonneg (by norm_num [ki]) hn
  have he : feedback x * (ki + stock x) = kB * ki := div_mul_cancel₀ _ hd.ne'
  apply le_of_mul_le_mul_right _ hd
  unfold floorM
  split
  · rename_i h₀
    unfold kB at he; unfold ki at he ⊢
    linarith only [he, h₀]
  · have hs := sq_nonneg (stock x - 1343)
    unfold kB at he; unfold ki at he ⊢
    linarith only [he, hw, hs]

theorem floor_net (x : X) :
    (warm x).netB = onB x * (eB - (warm x).b) - 100 * (warm x).b ∧
    (warm x).netC = onC x * (eC - (warm x).c) - 100 * (warm x).c := by
  simp [warm, State.netB, State.netC, State.assocB, State.assocC, view]

theorem floor_net_min (h : Feasible x) :
    -100 * (warm x).b ≤ (warm x).netB ∧ -100 * (warm x).c ≤ (warm x).netC := by
  obtain ⟨hb,hc⟩ := floor_net x
  have hB : 0 ≤ onB x := h.physical.otherB
  have hC : 0 ≤ onC x := h.physical.otherC
  exact ⟨by linarith only [hb, mul_nonneg hB (sub_nonneg.mpr h.physical.b_le)],
    by linarith only [hc, mul_nonneg hC (sub_nonneg.mpr h.physical.c_le)]⟩

theorem floor_Bu (h : Feasible x) (hw : stock x ≤ 1343) :
    4.69 * boundBu x ≤ Bu x ∧ Bu x ≤ 9.972 * boundBu x := by
  have hn : 0 ≤ boundBu x := add_nonneg (h.pos _) (h.pos _)
  obtain ⟨lo,hi⟩ := floor_feedback_bounds h hw
  exact ⟨mul_le_mul_of_nonneg_right lo hn, mul_le_mul_of_nonneg_right hi hn⟩

theorem floor_B (h : Feasible x) (hw : stock x ≤ 1343) :
    4.69 * (warm x).b ≤ (warm x).B := by
  have hh : (warm x).B = feedback x * (warm x).b := rfl
  rw [hh]
  exact mul_le_mul_of_nonneg_right (floor_feedback_bounds h hw).1 h.physical.b

theorem floor_C_cap (h : Feasible x) :
    (warm x).C ≤ 40.22 * (warm x).c := by
  have hc : (warm x).C = Cs x + Cu x := partition_C 0 0 x
  have hs : Cs x ≤ 20.11 * (warm x).c :=
    (Cs_upper h.pos 0 0).trans (mul_le_mul_of_nonneg_right (by norm_num [kC]) h.physical.c)
  have hu : Cu x ≤ 20.11 * (warm x).c :=
    (Cu_upper h.pos 0 0).trans (mul_le_mul_of_nonneg_right (by norm_num [kC]) h.physical.c)
  linarith only [hc, hs, hu]

/-- Dominant saturated donors can pay for nearly all occupied PlsB
at the saturated weight. PlsC pays the remaining unsaturated part. -/
theorem floorH_B (h : Feasible x)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x))
    (hw : stock x ≤ 1343) (hc : 9.92 * (warm x).c ≤ (warm x).C) :
    0.628 * ((warm x).B + 0.003 * ((warm x).netB - (warm x).B)) ≤ floorH x p := by
  have hn := (floor_net_min h).2
  have he : (warm x).B = Bs x + Bu x := h.absent.B 0 0
  have hu := (floor_Bu h hw).2
  unfold floorH
  rcases hp with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · unfold lag at hd
    linarith only [he, hn, hu, hc, hd, h.physical.c]
  · have hl := h.lag_rate hd
    rw [← partition_C 0 0] at hl
    change lagRate x ≤ -100 * lag x - Bu x + 1.13 * (warm x).C at hl
    unfold lag at hd hl
    linarith only [he, hn, hu, hc, hd, hl, h.physical.c]

/-- A rapidly binding unsaturated pool carries the full PlsC weight.
When the lag term is active, unsaturated PlsB occupancy supplies its cost. -/
theorem floorH_C (h : Feasible x)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x))
    (hw : stock x ≤ 1343) :
    0.408 * ((warm x).C + 0.005 * ((warm x).netC - (warm x).C)) ≤ floorH x p := by
  have hn := (floor_net_min h).1
  have he : (warm x).B = Bs x + Bu x := h.absent.B 0 0
  have hb : 0 ≤ Bs x := mul_nonneg (feedback_nonnegative h.pos)
    (add_nonneg (h.pos _) (h.pos _))
  have hu : 0 ≤ Bu x := mul_nonneg (feedback_nonnegative h.pos)
    (add_nonneg (h.pos _) (h.pos _))
  have hl := floor_B h hw
  unfold floorH
  rcases hp with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · linarith only [hn, he, hl, hb, hu]
  · have hr := h.lag_rate hd
    rw [← partition_C 0 0] at hr
    change lagRate x ≤ -100 * lag x - Bu x + 1.13 * (warm x).C at hr
    unfold lag at hd hr
    linarith only [hn, he, hl, hb, hu, hr, hd, floor_C_cap h, (floor_Bu h hw).1,
      h.physical.c]

theorem floor_large_sat (h : Feasible x)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x))
    (hw : stock x ≤ 1343) (hc : 9.92 * (warm x).c ≤ (warm x).C)
    (hs : 2 ≤ x a16 + x a18) : floorM (stock x) ≤ floorH x p := by
  apply le_trans _ (floorH_B h hp hw hc)
  let t := warm x
  have hf : 0 ≤ eB - t.b := sub_nonneg.mpr h.physical.b_le
  have ho : 2000 ≤ onB x := by
    unfold onB
    linarith only [hs, show 0 ≤ x u16 from h.pos _, show 0 ≤ x u18 from h.pos _]
  have hb : t.B = feedback x * t.b := rfl
  have he : t.netB = onB x * (eB - t.b) - 100 * t.b := (floor_net x).1
  have hm := floor_feedback_scaled h hw
  have ht := mul_le_mul_of_nonneg_right hm h.physical.b
  have hu := mul_le_mul_of_nonneg_right (floorM_cap (stock x)) hf
  have ha := mul_le_mul_of_nonneg_right ho hf
  have hv : 0.45 ≤ eB := by norm_num [eB]
  have hx : 0 ≤ floorM (stock x) := by
    unfold floorM
    split <;> linarith only [hw]
  change floorM (stock x) ≤ 0.628 * (t.B + 0.003 * (t.netB - t.B))
  change floorM (stock x) * t.b ≤ 0.628 * 0.45 * (0.997 * feedback x - 0.3) * t.b at ht
  linarith only [ht, hu, ha, he, hb, hf, mul_le_mul_of_nonneg_left hv hx]

theorem floor_large_unsat (h : Feasible x)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x))
    (hw : stock x ≤ 1343) (hc : 9.92 * (warm x).c ≤ (warm x).C)
    (hu : 2 ≤ x u16 + x u18 + x u20) : floorM (stock x) ≤ floorH x p := by
  apply le_trans (floorM_cap _)
  apply le_trans _ (floorH_C h hp hw)
  have ho : 2000 ≤ onC x := by
    unfold onC kon
    linarith only [hu, show 0 ≤ x a16 from h.pos _]
  have hf := sub_nonneg.mpr h.physical.c_le
  have he : 0.399 ≤ eC := by norm_num [eC]
  linarith only [mul_le_mul_of_nonneg_right ho hf, (floor_net x).2,
    hc, he, hf, h.physical.c]

theorem floor_lag_cost (h : Feasible x)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x))
    (hc : 9.92 * (warm x).c ≤ (warm x).C) :
    p * lagRate x ≤ 1.13 * (warm x).C := by
  rcases hp with ⟨rfl, _⟩ | ⟨rfl, hd⟩
  · linarith only [hc, h.physical.c]
  · have hl := h.lag_rate hd
    rw [← partition_C 0 0] at hl
    have hu : 0 ≤ Bu x := mul_nonneg (feedback_nonnegative h.pos)
      (add_nonneg (h.pos _) (h.pos _))
    change lagRate x ≤ -100 * lag x - Bu x + 1.13 * (warm x).C at hl
    linarith only [hl, hu, hd]

/-- At small binding intensity either enzyme can cover a term
proportional to that intensity, up to 1000 per second. -/
theorem floorH_partial (h : Feasible x)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x))
    (hw : stock x ≤ 1343) (hc : 9.92 * (warm x).c ≤ (warm x).C)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr₁ : r ≤ 1000) (hs₁ : s ≤ 1000)
    (hr₂ : r ≤ onB x) (hs₂ : s ≤ onC x) : 0.00069 * (r + s) ≤ floorH x p := by
  have hb : 0 ≤ Bs x := mul_nonneg (feedback_nonnegative h.pos)
    (add_nonneg (h.pos _) (h.pos _))
  have he : (warm x).B = Bs x + Bu x := h.absent.B 0 0
  have hB := mul_le_mul_of_nonneg_right hr₂ (sub_nonneg.mpr h.physical.b_le)
  have hC := mul_le_mul_of_nonneg_right hs₂ (sub_nonneg.mpr h.physical.c_le)
  have hr₃ := mul_le_mul_of_nonneg_right hr₁ h.physical.b
  have hs₃ := mul_le_mul_of_nonneg_right hs₁ h.physical.c
  have hr₄ := mul_le_mul_of_nonneg_left (show 0.45 ≤ eB by norm_num [eB]) hr
  have hs₄ := mul_le_mul_of_nonneg_left (show 0.399 ≤ eC by norm_num [eC]) hs
  have hbr : 0 ≤ r * (eB - (warm x).b) := mul_nonneg hr (sub_nonneg.mpr h.physical.b_le)
  have hcr : 0 ≤ s * (eC - (warm x).c) := mul_nonneg hs (sub_nonneg.mpr h.physical.c_le)
  unfold floorH
  linarith only [hb, he, hB, hC, hr₃, hs₃, hr₄, hs₄, hbr, hcr, hr, hs, hc, h.physical.b,
    h.physical.c, (floor_net x).1, (floor_net x).2, floor_B h hw, floor_lag_cost h hp hc]

theorem floorH_lower (h : Feasible x)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x))
    (hw : stock x ≤ 1343) (hc : 9.92 * (warm x).c ≤ (warm x).C) :
    0.69 * min (longchain x) 1 ≤ floorH x p := by
  have hn : 0 ≤ onB x := h.physical.otherB
  have hm : 0 ≤ onC x := h.physical.otherC
  have ha : 1000 * longchain x ≤ onB x + onC x := by
    unfold longchain onB onC kon
    linarith only [show 0 ≤ x a16 from h.pos _, show 0 ≤ x u16 from h.pos _,
      show 0 ≤ x u18 from h.pos _, show 0 ≤ x u20 from h.pos _]
  have he := floorH_partial h hp hw hc (le_min hn (by norm_num : (0 : ℝ) ≤ 1000))
    (le_min hm (by norm_num : (0 : ℝ) ≤ 1000)) (min_le_right _ _) (min_le_right _ _)
    (min_le_left _ _) (min_le_left _ _)
  apply le_trans _ he
  rcases le_total (onB x) 1000 with h₁ | h₁ <;> rcases le_total (onC x) 1000 with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
    linarith only [ha, min_le_left (longchain x) 1]
  · rw [min_eq_left h₁, min_eq_right h₂]
    linarith only [hn, min_le_right (longchain x) 1]
  · rw [min_eq_right h₁, min_eq_left h₂]
    linarith only [hm, min_le_right (longchain x) 1]
  · rw [min_eq_right h₁, min_eq_right h₂]
    linarith only [min_le_right (longchain x) 1]

/-- A rational lower bound on the fractional inhibition factor.
The base lies in [1/2,1]. The exponent exceeds one by at most 0.01. -/
theorem floor_inhibition {u : ℝ} (hl : 0.5 ≤ u) (hu : u ≤ 1) :
    u / 1.01 ≤ u ^ accExponent := by
  have hp : 0 < u := by linarith only [hl]
  have hr : (1 / 1.01 : ℝ) ≤ u ^ (0.01 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 100) (by decide) (Real.rpow_nonneg hp.le _)
    rw [← Real.rpow_mul_natCast hp.le, show (0.01 : ℝ) * ↑(100 : ℕ) = 1 by norm_num,
      Real.rpow_one]
    exact le_trans (by norm_num) hl
  have he : u ^ ((1 : ℝ) + 0.01) ≤ u ^ accExponent :=
    Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num [accExponent])
  rw [Real.rpow_add hp, Real.rpow_one] at he
  rw [show u / 1.01 = u * (1 / 1.01) by ring]
  exact (mul_le_mul_of_nonneg_left hr hp.le).trans he

theorem floor_acc {f n : ℝ} (h : Feasible x)
    (hf : f ≤ x acp) (hf₀ : 0 ≤ f)
    (hn : longchain x ≤ n) (hn₁ : n ≤ 4) :
    54 * f / (10 + f) * (4.97 / (4.97 + n) / 1.01) ≤ acc x := by
  have ha : 0 ≤ x acp := h.pos _
  have hs := longchain_nonneg x h.pos
  have ht := hs.trans hn
  have hd : 0 < accKi + longchain x := add_pos_of_pos_of_nonneg (by norm_num [accKi]) hs
  have h₁ : 0.5 ≤ accKi / (accKi + longchain x) := by
    rw [le_div_iff₀ hd]
    unfold accKi
    linarith only [hn, hn₁]
  have h₂ : accKi / (accKi + longchain x) ≤ 1 := by
    rw [div_le_iff₀ hd]
    linarith only [hs]
  have h₃ : 4.97 / (4.97 + n) ≤ accKi / (accKi + longchain x) := by
    rw [div_le_div_iff₀ (by positivity) hd]
    unfold accKi
    linarith only [hn, hs]
  have h₄ : 54 * f / (10 + f) ≤ bi 100 acetyl (x acp) 500 10 := by
    unfold bi acetyl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hf, hf₀, mul_nonneg hf₀ ha]
  exact mul_le_mul h₄
    ((div_le_div_of_nonneg_right h₃ (by norm_num)).trans (floor_inhibition h₁ h₂))
    (by positivity) (by exact le_trans (by positivity) h₄)

theorem floor_initiation {m : ℝ} (h : Feasible x)
    (hh : x fabH = start fabH) (hm : m ≤ x mal) (hm₀ : 0 ≤ m) :
    7.86 * m / (2 + m) ≤ initiation x := by
  have hn : 0 ≤ x mal := h.pos _
  unfold initiation
  rw [hh]
  simp only [start, bi, acetyl]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hm, hm₀, mul_nonneg hm₀ hn]

/-- With little malonyl and few mature donors, most ACP must be free.
A small amount of acyl transfer pays the remaining cost as inhibition grows. -/
theorem floor_sparse_low (h : Feasible x)
    (hf : 39 ≤ x acp + x mal + longchain x)
    (hn : longchain x ≤ 4) (hm : x mal ≤ 2) :
    1.39 ≤ 0.038 * acc x + 0.69 * min (longchain x) 1 := by
  have ha : 33 ≤ x acp := by linarith only [hf, hn, hm]
  rcases le_total (longchain x) 0.25 with h₁ | h₁
  · have he := floor_acc h ha (by norm_num) h₁ (by norm_num)
    have h₀ : 0 ≤ min (longchain x) 1 := le_min (longchain_nonneg x h.pos) zero_le_one
    linarith only [he, h₀]
  rcases le_total (longchain x) 1 with h₂ | h₂
  · have he := floor_acc h ha (by norm_num) h₂ (by norm_num)
    rw [min_eq_left h₂]
    linarith only [he, h₁]
  · have he := floor_acc h ha (by norm_num) hn le_rfl
    rw [min_eq_right h₂]
    linarith only [he]

theorem floor_sparse (h : Feasible x)
    (hh : x fabH = start fabH) (hf : 39 ≤ x acp + x mal + longchain x)
    (hn : longchain x ≤ 4) :
    1.39 ≤ 0.198 * initiation x + 0.038 * acc x + 0.69 * min (longchain x) 1 := by
  have hi := initiation_rate.nonneg x h.pos
  have ha := acc_rate.nonneg x h.pos
  have h₀ : 0 ≤ min (longchain x) 1 := le_min (longchain_nonneg x h.pos) zero_le_one
  rcases le_total (x mal) 2 with hm | hm
  · linarith only [floor_sparse_low h hf hn hm, hi]
  rcases le_total 20 (x mal) with hx | hx
  · linarith only [floor_initiation h hh hx (by norm_num), ha, h₀]
  have he := floor_initiation h hh hm (by norm_num)
  rcases le_total 1 (longchain x) with h₁ | h₁
  · rw [min_eq_right h₁]
    linarith only [he, ha]
  · have hl : 18 ≤ x acp := by linarith only [hf, hx, h₁]
    linarith only [he, floor_acc h hl (by norm_num) h₁ (by norm_num), h₀]

/-- Supply bound for both signs of the occupancy comparison. The ACP
hypothesis follows by subtracting early intermediates and bound complexes
from the conserved carrier count. -/
theorem supply_floor (h : Feasible x)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x))
    (hw : stock x ≤ 1343) (hc : 9.92 * (warm x).c ≤ (warm x).C)
    (hh : x fabH = start fabH) (hf : 39 ≤ x acp + x mal + longchain x) :
    floorM (stock x) ≤ 0.198 * initiation x + 0.038 * acc x + floorH x p := by
  have hi := initiation_rate.nonneg x h.pos
  have ha := acc_rate.nonneg x h.pos
  rcases le_total 2 (x a16 + x a18) with hs | hs
  · linarith only [floor_large_sat h hp hw hc hs, hi, ha]
  rcases le_total 2 (x u16 + x u18 + x u20) with hu | hu
  · linarith only [floor_large_unsat h hp hw hc hu, hi, ha]
  have hn : longchain x ≤ 4 := by unfold longchain; linarith only [hs, hu]
  linarith only [floorH_lower h hp hw hc, floor_sparse h hh hf hn, floorM_cap (stock x)]

end Bridge
