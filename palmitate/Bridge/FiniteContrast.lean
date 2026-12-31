module

public import Bridge.Finite
public import Turnover.Transient

/-!
# Comparing donor models from a common event state

A large PA store would help either model. Use that same PA store in
both estimates. A declining allowance for the PA left to convert gives
a cumulative lower bound when the free concentration stays fixed.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

/-- Credit for PA still awaiting conversion after t seconds. -/
def paCredit (t : ℝ) := 710 - 0.75*t + 0.000035*t^2

theorem paCredit_deriv (t : ℝ) :
    HasDerivAt paCredit (-0.75 + 0.00007*t) t := by
  have h := hasDerivAt_id' t
  apply (((h.const_mul 0.75).const_sub 710).add ((h.pow 2).const_mul 0.000035)).congr_deriv
  ring

theorem paCredit_cap {t : ℝ} (ht : t ∈ Icc 0 600) : paCredit t ≤ 710 := by
  unfold paCredit
  linarith only [ht.1, mul_le_mul_of_nonneg_right ht.2 ht.1]

theorem paCredit_rate {x : State} {t : ℝ} (ht : t ∈ Icc 0 600)
    (hx : x.Physical) (hl : paCredit t ≤ x.second) :
    1.966 - 0.00007*t < x.J := by
  have hc := hx.c_le
  unfold State.second v at hl
  unfold eC at hc
  apply State.plenty_PA hx (p := paCredit t - 1) (by linarith only [hl,hc])
    (by unfold vmax; linarith only [ht.1])
  refine over_interval (fun s =>
    (1.966 - 0.00007*s) * (10 + (paCredit s - 1)) < vmax * (paCredit s - 1))
    (by norm_num [paCredit,vmax]) ?_ ht.1 ht.2
  intro y hy
  unfold paCredit vmax
  apply sub_pos.mp
  field_simp
  ring_nf
  positivity

/-- With the donor held at 5 µM, gross output over 600 seconds
includes a credit for up to 710 µM of the initial PA pool. -/
theorem hold_credit {z : ℝ → State} (hz : Balance z (Icc 0 600))
    (hd : Clamped z (Icc 0 600)) (ht : (z 0).W + (z 0).P ≤ 2740) :
    min (z 0).P 710 + 457 ≤ (z 600).G - (z 0).G := by
  let A (t : ℝ) := (z t).G - 1.216*t
  let k := min (z 0).P 710 + (z 0).G
  have target : Target 2740 1.216 := by
    constructor <;> norm_num [u, growth, ki, kB, eB]
  have ha (t) (h : t ∈ Icc (0 : ℝ) 600) :
      HasDerivWithinAt A ((z t).J - 1.216) (Icc 0 600) t :=
    ((hz.dG t h).sub ((hasDerivWithinAt_id t _).const_mul 1.216)).congr_deriv (by ring)
  have df (t) (h : t ∈ Icc (0 : ℝ) 600) := ((ha t h).add_const 2740).sub (hz.dW t h)
  have dg (t) (h : t ∈ Icc (0 : ℝ) 600) :=
    (ha t h).add (((hz.dP t h).add (hz.dL t h)).add ((hz.db t h).const_mul u))
  have dh (t) (h : t ∈ Icc (0 : ℝ) 600) :=
    (ha t h).add (((hz.dP t h).add_const 0.21).add ((hz.dc t h).const_mul v))
  have dj (t) (h : t ∈ Icc (0 : ℝ) 600) :=
    (ha t h).fun_add (paCredit_deriv t).hasDerivWithinAt
  suffices hh : k ≤ A 600 + paCredit 600 by
    unfold A k paCredit at hh
    linarith only [hh]
  refine (four_bounds (f := fun s => A s + 2740 - (z s).W)
    (g := fun s => A s + (z s).first) (h := fun s => A s + (z s).second)
    (j := fun s => A s + paCredit s) (k := k)
    (fun s hs => (df s hs).continuousWithinAt)
    (fun s hs => (dg s hs).continuousWithinAt)
    (fun s hs => (dh s hs).continuousWithinAt)
    (fun s hs => (dj s hs).continuousWithinAt) ?_ ?_ 600 (by norm_num)).2.2.2
  · have hx := hz.physical 0 (by norm_num)
    have hm := min_le_left (z 0).P 710
    have hu := min_le_right (z 0).P 710
    unfold A k paCredit
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ht,hm,hu, State.first_ge hx, State.second_ge hx]
  intro s hs
  have hx := hz.physical s hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ h
    refine ⟨_, df s hs, ?_⟩
    unfold State.removal growth
    linarith only [paCredit_cap hs,h]
  · intro _ h
    have hn := (State.P_nonneg _ hx).trans (State.first_ge hx)
    have hb := State.first_rate target hx (hd s hs) (by linarith only [h,hn])
    exact ⟨_, dg s hs, by linarith only [hb]⟩
  · intro _ h
    have hc := State.second_rate hx (hd s hs) (enough_L hx (by linarith only [h]))
    exact ⟨_, dh s hs, by linarith only [hc]⟩
  · intro _ h
    have hj := paCredit_rate hs hx (by linarith only [h])
    exact ⟨_, dj s hs, by linarith only [hj]⟩

variable {pre z y : ℝ → X} {d : ℝ → ℝ} {T γ : ℝ}

/-- The second donor must come from the available acyl chains even
when a large LPA stock is present. Combine this with the total cap. -/
theorem Reserve.paired_ceiling (h : Reserve 0 T d z)
    (hp : Phase 0 8000 pre) (h0 : pre 0 = start) (he : z 0 = pre 8000)
    (hd : d 0 = 5) (ht : 0 ≤ T) :
    produced z T ≤ min (warm (pre 8000)).P 710 + 55.00001 := by
  have hh := h.finite_ceiling hp h0 he hd (right_mem_Icc.mpr ht)
  have hc := h.second_donor hp h0 he (left_mem_Icc.mpr ht)
  have hm : malonylMade 0 z T = 0 := by simp [malonylMade]
  rw [produced_zero, he, hm] at hc
  change 7 * (produced z T - 0) ≤ 0 + 7 * externalUsed d z T +
        7 * (50.00001 + (warm (pre 8000)).P) at hc
  have hu := h.external_limit (right_mem_Icc.mpr ht)
  rw [← sub_le_iff_le_add, le_min_iff]
  constructor <;> linarith only [hh, hc, hu, hd]

/-- Same source state, same 5 µM level at the switch. With ACC_FabD
stopped in the finite model, the clamped model makes over 400 µM
more in 600 seconds than the finite model can make in any finite
time. The clamped multiplier may also be zero. -/
theorem Reserve.contrast (h : Reserve 0 T d z)
    (hp : Phase 0 8000 pre) (h0 : pre 0 = start) (he : z 0 = pre 8000)
    (hd : d 0 = 5) (ht : 0 ≤ T) (hy : VariantPhase γ 5 600 y) (hg : 0 ≤ γ)
    (hf : y 0 = pre 8000) :
    produced z T + 400 < produced y 600 ∧ 1.52 * produced z T < produced y 600 := by
  have ha : (8000 : ℝ) ∈ Icc 0 8000 := by norm_num
  have hc : Totals (pre 0) := h0.symm ▸ start_totals
  have hb := hy.balance hg (by norm_num) (hf.symm ▸ hp.totals le_rfl hc 8000 ha)
  have hi : (trace 5 y 0).W + (trace 5 y 0).P ≤ 2740 := by
    change stock (y 0) + (warm (y 0)).P ≤ 2740
    rw [hf]
    have hv := (hp.enclosed h0 ha).total
    unfold inventory at hv
    linarith only [hv, State.L_nonneg _ (hp.feasible h0 ha).physical]
  have hw : min (warm (y 0)).P 710 + 457 ≤ produced y 600 - produced y 0 :=
    hold_credit hb (fun _ _ => rfl) hi
  rw [hf, produced_zero] at hw
  have hu := h.paired_ceiling hp h0 he hd ht
  have hm := h.finite_ceiling hp h0 he hd (right_mem_Icc.mpr ht)
  constructor <;> linarith only [hw, hu, hm]

end Bridge
