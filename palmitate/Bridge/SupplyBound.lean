module

public import Bridge.CurvedBound
public import Bridge.Early
public import Bridge.Potential

/-! The two candidate signs of the occupancy correction are kept as
separate differentiable expressions. At contact the smaller auxiliary
stock is active. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

def SignOK (x : X) (p : ℝ) :=
  (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x)

def reserve (p : ℝ) (x : X) := Ls x - Lu x + E p x + 250
def reserveRate (p : ℝ) (x : X) := Bs x - Cs x - (Bu x - Cu x) + ERate p x
def supplyGap (x : X) (i : Fin 4) (p : ℝ) :=
  95 + (0.19 * transferred x + factor (stock x) * reserve p x) - levelQ x i

def supplyRate (x : X) (i : Fin 4) (p : ℝ) :=
  0.19 * (through x - (warm x).removal) +
    (factorRate (stock x) * stockRate x * reserve p x + factor (stock x) * reserveRate p x)
    - rateQ x i

variable {x : X} {i : Fin 4} {p t T : ℝ} {z : ℝ → X} {I : Set ℝ}

theorem sign_exists (x : X) : ∃ p : Bool, SignOK x (if p then 1 else 0) := by
  rcases le_total (lag x) 0 with h | h
  · exact ⟨false, Or.inl ⟨rfl,h⟩⟩
  · exact ⟨true, Or.inr ⟨rfl,h⟩⟩

theorem sign_minimum (h : Feasible x) (p : Bool)
    (hmin : ∀ q : Bool, supplyGap x i (if p then 1 else 0) ≤
      supplyGap x i (if q then 1 else 0)) :
    SignOK x (if p then 1 else 0) := by
  have he (r : Bool) : reserve (if p then 1 else 0) x ≤ reserve (if r then 1 else 0) x := by
    apply le_of_mul_le_mul_left _ (factor_pos (stock_nonneg h.pos))
    have ht := hmin r
    unfold supplyGap at ht
    linarith only [ht]
  cases p
  · have hh := he true
    simp only [reserve, E, Bool.false_eq_true, ↓reduceIte] at hh
    exact Or.inl ⟨rfl, by linarith only [hh]⟩
  · have hh := he false
    simp only [reserve, E, Bool.false_eq_true, ↓reduceIte] at hh
    exact Or.inr ⟨rfl, by linarith only [hh]⟩

theorem reserve_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (h : Feasible (z t)) (p : ℝ) :
    HasDerivWithinAt (fun a => reserve p (z a)) (reserveRate p (z t)) I t :=
  (((Ls_deriv hz h.absent).sub (Lu_deriv hz h.absent)).add (E_deriv hz h p)).add_const _

theorem supplyGap_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (h : Feasible (z t)) (i : Fin 4) (p : ℝ) :
    HasDerivWithinAt (fun a => supplyGap (z a) i p) (supplyRate (z t) i p) I t := by
  have hf := (factor_deriv _ (stock_nonneg h.pos)).comp_hasDerivWithinAt t (stock_deriv hz)
  exact ((((transferred_deriv hz h.absent).const_mul 0.19).add
    (hf.mul (reserve_deriv hz h p))).const_add 95).sub (levelQ_deriv hz h i)

theorem Feasible.plentiful (h : Feasible x) (hi : Active x i) (hq : 95 ≤ levelQ x i) :
    9.92 * (warm x).c ≤ (warm x).C := by
  have he : (warm x).C = Cs x + Cu x := partition_C 0 0 x
  have hl := h.lag_upper
  have hcase : levelQ x i ≤ waiting x + 0.031 ∨ levelQ x i ≤ 1.4 * Lu x + 0.057 := by
    fin_cases i
    · left; change waiting x ≤ _; linarith only
    · left; change waiting x + 0.063 * lag x ≤ _; linarith only [hl]
    · right; change 1.4 * Lu x ≤ _; linarith only
    · right; change 1.4 * Lu x + 0.126 * lag x ≤ _; linarith only [hl]
  rcases hcase with hs | hu
  · linarith only [h.Cs_floor (h.large_s hi hq hs), he, Cu_nonneg h.pos]
  · linarith only [h.Cu_floor (large_u hq hu), he, Cs_nonneg h.pos]

theorem Phase.free_material (hz : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T) :
    39 ≤ z t acp + z t mal + longchain (z t) := by
  obtain ⟨hu, _, _, he⟩ := hz.early_cap h0 ht
  have h := hz.feasible h0 ht
  have hm := hz.carrier_const le_rfl ht
  rw [h0, carrier_start] at hm
  have hb := h.physical.b_le
  have hc := h.physical.c_le
  unfold warm at hb hc
  rw [h.absent.b_total] at hb
  rw [h.absent.c_total] at hc
  unfold eB at hb
  unfold eC at hc
  unfold carrier S U baseACP at hm
  unfold early at he
  unfold longchain
  linarith only [hm, hu, hb, hc, he]

theorem Phase.reserve_bounds (hz : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T)
    (hp : SignOK (z t) p) (hi : Active (z t) i) (hq : levelQ (z t) i ≤ 350) :
    0 ≤ reserve p (z t) ∧ reserve p (z t) ≤ 655 := by
  obtain ⟨hl,hu⟩ := hz.E_bounds h0 ht hp
  have h := hz.feasible h0 ht
  have hu' : 1.4 * Lu (z t) ≤ levelQ (z t) i := hi 2
  unfold reserve
  constructor <;> linarith only [hl,hu,hq,hu', (h.L_bounds hi).2.2, Ls_nonneg h.pos, Lu_nonneg h.pos]

theorem Phase.reserve_rate (hz : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T)
    (hp : SignOK (z t) p) (hi : Active (z t) i) (hq : 95 ≤ levelQ (z t) i)
    (hw : stock (z t) ≤ 1343) :
    floorM (stock (z t)) ≤ reserveRate p (z t) + 2 * through (z t) := by
  have h := hz.feasible h0 ht
  have hh := (hz.early_cap h0 ht).2.1
  have hl := (supply_floor h hp hw (h.plentiful hi hq) hh (hz.free_material h0 ht)).trans
    (h.supply_reduction p)
  unfold warm at hl
  rw [h.absent.B, partition_C] at hl
  unfold reserveRate through
  linarith only [hl]

theorem supply_margin {w r : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1343) (hr : r ≤ 655)
    (hp : factor w * r ≤ 255 - 0.19*w) :
    (0.19 + factorRate w * r) * (growth * w) < factor w * floorM w := by
  unfold floorM
  split
  next h =>
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hr (factorRate_pos hw).le) 0.19)
      (mul_nonneg (by norm_num [growth]) hw)) (supply_early hw h)
  next h => exact supply_late (le_of_not_ge h) hu hp

theorem Phase.supply_rises (hz : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T)
    (hp : SignOK (z t) p) (hi : Active (z t) i) (hq : levelQ (z t) i ≤ 350)
    (he : supplyGap (z t) i p = 0) : 0 < supplyRate (z t) i p := by
  have h := hz.feasible h0 ht
  have hw := stock_nonneg h.pos
  have ha := factor_pos hw
  obtain ⟨hl,hu⟩ := hz.reserve_bounds h0 ht hp hi hq
  have hv : stock (z t) ≤ transferred (z t) := by
    unfold transferred
    linarith only [State.P_nonneg _ h.physical, Lu_nonneg h.pos]
  unfold supplyGap at he
  have hcap : factor (stock (z t)) * reserve p (z t) ≤ 255 - 0.19 * stock (z t) := by
    linarith only [he, hv, hq]
  have hw' : stock (z t) ≤ 1343 := by linarith only [hcap, mul_nonneg ha.le hl]
  have hq' : 95 ≤ levelQ (z t) i := by linarith only [he, hw, hv, mul_nonneg ha.le hl]
  have hs := hz.reserve_rate h0 ht hp hi hq' hw'
  have hb := h.rate_before hi hq' (by linarith only [hw'])
  have ht' := supply_margin hw hw' hu hcap
  have hJ : 0 ≤ (warm (z t)).J := by
    unfold warm
    rw [J_sum]
    exact add_nonneg (add_nonneg (Jk_pos _ h.pos) (Jk_pos _ h.pos)) (Jk_pos _ h.pos)
  have hj := mul_nonneg (mul_nonneg (factorRate_pos hw).le hJ) hl
  have hr : (warm (z t)).removal = growth * stock (z t) := rfl
  unfold supplyRate stockRate
  rw [hr]
  linarith only [hb, ht', hj, mul_le_mul_of_nonneg_left hs ha.le,
    congrArg (· * through (z t)) (factor_split _ hw)]

end Bridge
