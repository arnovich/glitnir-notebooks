module

public import Bridge.Through
public import Budget.SupplyReader

/-!
# Crediting both shared precursor pools

The same PA and LPA that help the alternative also help the reference.
A lower bound on reference production that retains both pools gives
a necessary resource bound for every target fraction.
-/

@[expose] public section
noncomputable section
namespace Credit

open Bridge Turnover Set

variable {z : ℝ → State} {t : ℝ}

section Transfer

variable (hz : Balance z (Icc 0 600)) (hd : Clamped z (Icc 0 600))
    (hv : (z 0).W + (z 0).P + (z 0).L ≤ 2740) (hl : (z 0).L ≤ 737)
include hz hd hv hl

/-- Count a fraction of initial LPA in the second transfer. Whenever
this estimate would fail, enough LPA is available for PlsC to catch up. -/
theorem second (ht : t ∈ Icc 0 600) :
    (z 0).P + Delivery.target t + (z 0).L * t / 4000 - 0.217 ≤
      (z t).P + ((z t).G - (z 0).G) := by
  let f (s : ℝ) := (z s).G + (z s).P + 0.21 + v*(z s).c -
    Delivery.target s - (z 0).L/4000*s
  have der (s : ℝ) (hs : s ∈ Icc 0 600) :
      HasDerivWithinAt f ((z s).C + v*((z s).netC - (z s).C)
        - Delivery.rate s - (z 0).L/4000) (Icc 0 600) s := by
    apply ((((((hz.dG s hs).fun_add (hz.dP s hs)).add_const 0.21).fun_add
      ((hz.dc s hs).const_mul v)).fun_sub (Delivery.target_deriv s).hasDerivWithinAt).fun_sub
      ((hasDerivWithinAt_id s _).const_mul ((z 0).L/4000))).congr_deriv
    ring
  have nonneg := State.L_nonneg _ (hz.physical 0 (by norm_num))
  have start : (z 0).G + (z 0).P ≤ f 0 := by
    unfold f v Delivery.target
    linarith only [(hz.physical 0 (by norm_num)).c]
  have rise (s : ℝ) (hs : s ∈ Icc 0 600) (hf : f s < (z 0).G + (z 0).P) :
      Rising (Icc 0 600) f s := by
    have hx := hz.physical s hs
    have plenty : 0.2 ≤ (z s).L := by
      have hb := hx.b_le
      have hg := Delivery.first_floor hz hd hv s hs
      unfold eB at hb
      unfold f v at hf
      unfold Delivery.counted Delivery.first at hg
      linarith only [hb,hg,hf,hx.c,nonneg,mul_le_mul_of_nonneg_left hs.2 nonneg]
    refine ⟨_, der s hs, ?_⟩
    unfold Delivery.rate
    linarith only [State.second_rate hx (hd s hs) plenty, hs.2, hl]
  have hc := (hz.physical t ht).c_le
  have h := one_bound (fun s hs => (der s hs).continuousWithinAt) start rise t ht
  unfold eC at hc
  unfold f v at h
  linarith only [h,hc]

end Transfer

/-- Coordinates on the triangle of possible initial precursor amounts.
Here l and p denote the two amounts divided by 737 µM. -/
def blend (l p a b c : ℝ) := (1-l-p)*a + l*b + p*c

def curve (l p t : ℝ) :=
  blend l p (1.3*t - 20) (1.5*t - 36) (1.973*t - 0.000023*t^2)

def slope (l p t : ℝ) := blend l p 1.3 1.5 (1.973 - 0.000046*t)

def leftPA (l p t : ℝ) := blend l p 19 34 (734 - 0.627*t)

variable {l p : ℝ}

/-- If gross production is below the curve, the second transfer
has left at least this much PA still to convert. -/
theorem remaining (hu : 0 ≤ l) (hv : 0 ≤ p) (hw : l + p ≤ 1) (ht : t ∈ Icc 0 600) :
    curve l p t + leftPA l p t ≤
      737*p + Delivery.target t + 737*l*t/4000 - 0.217 := by
  have low : 1.3*t - 20 + 19 ≤ Delivery.target t - 0.217 := by
    unfold Delivery.target
    linarith only [ht.1,sq_nonneg t]
  have mid : 1.5*t - 36 + 34 ≤ Delivery.target t + 737*t/4000 - 0.217 := by
    unfold Delivery.target
    linarith only [ht.1,sq_nonneg t]
  have high : 1.973*t - 0.000023*t^2 + (734 - 0.627*t) ≤
      737 + Delivery.target t - 0.217 := by
    unfold Delivery.target
    linarith only [ht.1,sq_nonneg (t-200)]
  unfold curve leftPA blend
  linarith only [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_left mid hu, mul_le_mul_of_nonneg_left high hv]

/-- At each corner the saturation lower bound beats the required rate.
Interpolation preserves this since higher rates are paired with more PA. -/
theorem speed (hu : 0 ≤ l) (hv : 0 ≤ p) (hw : l + p ≤ 1) (ht : t ∈ Icc 0 600) :
    slope l p t < vmax ∧ slope l p t * (10 + leftPA l p t) < vmax * leftPA l p t := by
  let q := 1.973 - 0.000046*t
  let a := 734 - 0.627*t
  have hq : 1.5 ≤ q := by unfold q; linarith only [ht.2]
  have ha : 34 ≤ a := by unfold a; linarith only [ht.2]
  have h0 := sub_nonneg.mpr hw
  change blend l p 1.3 1.5 q < vmax ∧
    blend l p 1.3 1.5 q * (10 + blend l p 19 34 a) < vmax * blend l p 19 34 a
  constructor
  · have hmax : q < vmax := by unfold q vmax; linarith only [ht.1]
    unfold blend
    linarith only [hmax, mul_nonneg h0 (show 0 ≤ q-1.3 by linarith only [hq]),
      mul_nonneg hu (sub_nonneg.mpr hq)]
  have low : 1.3*(10+19) + 0.01 ≤ vmax*19 := by norm_num [vmax]
  have mid : 1.5*(10+34) + 0.01 ≤ vmax*34 := by norm_num [vmax]
  have high : q*(10+a) + 0.01 ≤ vmax*a := by
    unfold q a vmax
    linarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have d₁ := mul_nonneg (mul_nonneg h0 hv) (mul_nonneg
    (show 0 ≤ q-1.3 by linarith only [hq]) (show 0 ≤ a-19 by linarith only [ha]))
  have d₂ := mul_nonneg (mul_nonneg hu hv) (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ha))
  unfold blend
  linarith only [d₁,d₂,mul_nonneg h0 hu,mul_le_mul_of_nonneg_left low h0,
    mul_le_mul_of_nonneg_left mid hu,mul_le_mul_of_nonneg_left high hv]

theorem curve_deriv (l p t : ℝ) : HasDerivAt (curve l p) (slope l p t) t := by
  have ht := hasDerivAt_id' t
  apply ((((ht.const_mul 1.3).sub_const 20).const_mul (1-l-p)).fun_add
    (((ht.const_mul 1.5).sub_const 36).const_mul l) |>.fun_add
      (((ht.const_mul 1.973).fun_sub ((ht.pow 2).const_mul 0.000023)).const_mul p)).congr_deriv
  unfold slope blend
  ring

/-- At every time through 600 s the clamped trajectory exceeds
the interpolated lower curve, using only the two initial pool amounts. -/
theorem gross_floor (hz : Balance z (Icc 0 600)) (hd : Clamped z (Icc 0 600))
    (hv : (z 0).W + (z 0).P + (z 0).L ≤ 2740) (hl : (z 0).L + (z 0).P ≤ 737)
    (ht : t ∈ Icc 0 600) :
    curve ((z 0).L/737) ((z 0).P/737) t ≤ (z t).G - (z 0).G := by
  let l := (z 0).L/737
  let p := (z 0).P/737
  have hx := hz.physical 0 (by norm_num)
  have hn := State.P_nonneg _ hx
  have hw : l+p ≤ 1 := by unfold l p; linarith only [hl]
  have hl' : 0 ≤ l := by unfold l; linarith only [State.L_nonneg _ hx]
  have hp' : 0 ≤ p := by unfold p; linarith only [hn]
  let f (s : ℝ) := (z s).G - (z 0).G - curve l p s
  have der (s : ℝ) (hs : s ∈ Icc 0 600) :
      HasDerivWithinAt f ((z s).J - slope l p s) (Icc 0 600) s :=
    ((hz.dG s hs).sub_const _).fun_sub (curve_deriv l p s).hasDerivWithinAt
  have start : 0 ≤ f 0 := by
    unfold f curve blend
    linarith only [hl',hw]
  have rise (s : ℝ) (hs : s ∈ Icc 0 600) (hf : f s < 0) : Rising (Icc 0 600) f s := by
    have hc := second hz hd hv (by linarith only [hl,hn]) hs
    have hpa : leftPA l p s ≤ (z s).P := by
      unfold f at hf
      have el : 737*l = (z 0).L := by unfold l; ring
      have ep : 737*p = (z 0).P := by unfold p; ring
      have hb := remaining hl' hp' hw hs
      rw [el,ep] at hb
      linarith only [hc,hf,hb]
    obtain ⟨hq,hj⟩ := speed hl' hp' hw hs
    exact ⟨_,der s hs,sub_pos.mpr (State.plenty_PA (hz.physical s hs) hpa hq hj)⟩
  exact sub_nonneg.mp
    (one_bound (fun s hs => (der s hs).continuousWithinAt) start rise t ht)

variable {κ F Z η : ℝ} {pre y : ℝ → X}

/-- At the shared event, use the proved inventory and precursor
bounds. No assumption of exact balance at that time is needed. -/
theorem reference (h : Change κ pre y) :
    760 + (104/737)*(warm (pre 8000)).L + (415.52/737)*(warm (pre 8000)).P ≤
      produced y 600 := by
  have hi : (trace 5 y 0).L + (trace 5 y 0).P ≤ 737 := by
    change (warm (y 0)).L + (warm (y 0)).P ≤ 737
    rw [h.event]
    exact h.before.precursor_bound h.initial (by norm_num)
  have hc : curve ((warm (y 0)).L/737) ((warm (y 0)).P/737) 600 ≤
      produced y 600 - produced y 0 :=
    gross_floor h.balance (fun _ _ => rfl) h.event_bound.le hi (by norm_num)
  rw [h.event,produced_zero] at hc
  unfold curve blend at hc
  linarith only [hc]

/-- At most one chain per LPA, two per PA, and the remaining
carrier and supply allowances. Eliminating the shared amounts gives
a necessary resource line over the full interval of target fractions. -/
theorem price (h : Change κ pre y)
    (cost : 2*F ≤ 50.00001 + (warm (pre 8000)).L + 2*(warm (pre 8000)).P + Z)
    (lo : 0 ≤ η) (hi : η ≤ 1) (target : η*produced y 600 ≤ F) :
    2351.04*η - 1524.00001 ≤ Z := by
  have ha : (8000 : ℝ) ∈ Icc 0 8000 := by norm_num
  have hl := State.L_nonneg _ (h.before.feasible h.initial ha).physical
  have hp : (warm (pre 8000)).L + (warm (pre 8000)).P ≤ 737 :=
    h.before.precursor_bound h.initial ha
  have bound : 438.52 + (warm (pre 8000)).L/2 + (warm (pre 8000)).P ≤ produced y 600 := by
    linarith only [hl,hp,reference h]
  have hn : 0 ≤ 737 - ((warm (pre 8000)).L/2 + (warm (pre 8000)).P) := by
    linarith only [hl,hp]
  linarith only [target,cost,mul_le_mul_of_nonneg_left bound lo,
    mul_nonneg (sub_nonneg.mpr hi) hn]

theorem ninety (h : Change κ pre y)
    (cost : 2*F ≤ 50.00001 + (warm (pre 8000)).L + 2*(warm (pre 8000)).P + Z)
    (target : 0.9*produced y 600 ≤ F) : 591.93599 ≤ Z := by
  linarith only [price h cost (by norm_num) (by norm_num) target]

theorem full (h : Change κ pre y)
    (cost : 2*F ≤ 50.00001 + (warm (pre 8000)).L + 2*(warm (pre 8000)).P + Z)
    (target : produced y 600 ≤ F) : 827.03999 ≤ Z := by
  have hh : 1*produced y 600 ≤ F := by simpa using target
  linarith only [price h cost zero_le_one le_rfl hh]

end Credit
