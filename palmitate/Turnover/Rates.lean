module

public import Turnover.Model

/-! Lower rate estimates with small corrections for changing enzyme occupancy.
They hold even when both enzymes are initially free. -/

@[expose] public section
noncomputable section
namespace Turnover

/-- Coefficients of occupied PlsB and occupied PlsC. -/
def u : ℝ := 0.000644
def v : ℝ := 0.016

/-- Scalar checks on an upper stock scale and a target rate. -/
structure Target (X r : ℝ) : Prop where
  rate : r ≤ 1.448
  loss : r < growth * (X - 27)
  input : r < ((1 - u) * (kB * ki / (ki + X)) - 100 * u) * eB

theorem central : Target 2441 1.448 := by
  constructor <;> norm_num [growth, u, kB, ki, eB]

theorem wide : Target 2520 1.417 := by
  constructor <;> norm_num [growth, u, kB, ki, eB]

/-- It suffices to check the free and fully occupied endpoints. -/
theorem affine_floor {a b e y r : ℝ} (ha : r < a * e) (hb : r < b * e)
    (hy : 0 ≤ y) (he : y ≤ e) : r < a * (e - y) + b * y := by
  rcases le_total a b with h | h
  · linarith only [ha, mul_le_mul_of_nonneg_right h hy]
  · linarith only [hb, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr he)]

namespace State
variable {x : State}

def first (x : State) := x.P + x.L + u * x.b
def second (x : State) := x.P + 0.21 + v * x.c

theorem first_ge (hx : x.Physical) : x.P ≤ x.first := by
  unfold first u
  linarith only [x.L_nonneg hx, hx.b]

theorem second_ge (hx : x.Physical) : x.P ≤ x.second := by
  unfold second v
  linarith only [hx.c]

theorem first_rate {X r : ℝ} (h : Target X r) (hx : x.Physical)
    (hd : x.donor = 5) (hw : x.W ≤ X) :
    r < x.B + u * (x.netB - x.B) := by
  have ha : 5000 ≤ x.assocB := by
    unfold assocB
    rw [hd]
    linarith only [hx.otherB]
  have hb : (kB * ki / (ki + X)) * x.b ≤ x.B := by
    apply mul_le_mul_of_nonneg_right _ hx.b
    exact div_le_div_of_nonneg_left (by norm_num [kB, ki])
      (add_pos_of_pos_of_nonneg (by norm_num [ki]) hx.W) (by linarith only [hw])
  have hfree := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx.b_le)
  have hlo : r < (5000 * u) * eB :=
    h.rate.trans_lt (by norm_num [u, eB])
  have hf := affine_floor hlo h.input hx.b hx.b_le
  unfold netB
  unfold u at hf ⊢
  linarith only [hf, hfree, hb]

theorem second_rate (hx : x.Physical) (hd : x.donor = 5)
    (hl : 0.2 ≤ x.L) : 1.59 < x.C + v * (x.netC - x.C) := by
  have ha : 251 ≤ x.assocC := by
    unfold assocC
    rw [hd]
    linarith only [hx.otherC]
  have hc : 5.7 * x.c ≤ x.C := by
    have hh := sum_saturation x.l hx.l (K := km) (V := kC * x.c)
      (by norm_num [km]) (mul_nonneg (by norm_num [kC]) hx.c)
    apply le_trans _ hh
    change 5.7 * x.c ≤ kC * x.c * (x.L / (km + x.L))
    have hr : 5.7 ≤ kC * (x.L / (km + x.L)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by unfold km; linarith only [hl])]
      unfold kC km
      linarith only [hl]
    linarith only [mul_le_mul_of_nonneg_right hr hx.c]
  have hfree := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx.c_le)
  have hf := affine_floor (r := 1.59) (a := 251 * v) (b := (1-v)*5.7-100*v)
    (by norm_num [v, eC]) (by norm_num [v, eC]) hx.c hx.c_le
  unfold netC
  unfold v at hf ⊢
  linarith only [hc, hfree, hf]

theorem plenty_PA (hx : x.Physical) {p r : ℝ}
    (hp : p ≤ x.P) (hr : r < vmax) (h : r * (10 + p) < vmax * p) : r < x.J := by
  have hj := sum_saturation x.p hx.p (K := 10) (V := vmax)
    (by norm_num) (by norm_num [vmax])
  apply lt_of_lt_of_le _ hj
  change r < vmax * (x.P / (10 + x.P))
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith only [x.P_nonneg hx])]
  linarith only [h, mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hp)]

theorem final_rate (hx : x.Physical) (hp : 27 ≤ x.second) : 1.448 < x.J := by
  have hc := hx.c_le
  unfold eC at hc
  unfold second v at hp
  exact plenty_PA hx (p := 26.7) (by linarith only [hc, hp])
    (by norm_num [vmax]) (by norm_num [vmax])

end State
end Turnover
