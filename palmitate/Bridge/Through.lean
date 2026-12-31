module

public import Bridge.Backlog
public import Bridge.Cost
public import Turnover.Supply

/-!
# How much supply is required by the clamp?

A low PlsB turnover would require high PL during much of the window.
The associated growth loss then limits the stock that could sustain
the inhibition. Integrating a lower line for the turnover rate makes
this observation quantitative. A second comparison transfers the
estimate from PlsB to PlsC. No ceiling on PA at the event is needed.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

namespace Delivery

/-- A line below the PlsB rate, adjusted for changing enzyme occupancy.
The two endpoint checks correspond to empty and occupied PlsB. -/
theorem affine {x : State} (hx : x.Physical) (hd : x.donor = 5) :
    2.26779 - 0.000346*x.W < x.B + 0.001008*(x.netB - x.B) := by
  let f := kB * ki / (ki + x.W)
  have ha : 5000 ≤ x.assocB := by
    unfold State.assocB
    rw [hd]
    linarith only [hx.otherB]
  have hc : 2.26779 - 0.000346*x.W < 5000 * 0.001008 * eB := by
    unfold eB
    linarith only [hx.W]
  have hi : 2.26779 - 0.000346*x.W < ((1-0.001008)*f - 100*0.001008) * eB := by
    have hn : 0 < ki + x.W := add_pos_of_pos_of_nonneg (by norm_num [ki]) hx.W
    have hf : f * (ki + x.W) = kB * ki := div_mul_cancel₀ _ hn.ne'
    apply lt_of_mul_lt_mul_right _ hn.le
    have hs := sq_nonneg (2*0.000346*x.W - (2.26779 + 100*0.001008*eB - 0.000346*ki))
    unfold eB ki at hs ⊢
    unfold ki kB at hf
    linarith only [hs,hf]
  have hl := affine_floor hc hi hx.b hx.b_le
  have hm := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx.b_le)
  change 2.26779 - 0.000346*x.W < f*x.b + 0.001008*(x.netB - f*x.b)
  unfold State.netB
  linarith only [hl,hm]

def first (x : State) := x.G + x.P + x.L
def second (x : State) := x.G + x.P
def counted (x : State) := first x + 0.001008*x.b
def activity (x : State) := x.B + 0.001008*(x.netB-x.B)
def target (t : ℝ) := 1.31974*t + 0.00004369*t^2
def rate (t : ℝ) := 1.31974 + 0.00008738*t

theorem target_deriv (t : ℝ) : HasDerivAt target (rate t) t := by
  apply (((hasDerivAt_id' t).const_mul 1.31974).fun_add
    (((hasDerivAt_id' t).pow 2).const_mul 0.00004369)).congr_deriv
  unfold rate
  ring

theorem scalar {t : ℝ} (ht : t ∈ Icc 0 600) :
    rate t ≤ 2.26779 - 0.000346 * 2740 - (0.000346 + growth) * target t +
      growth * 2.26779 * t := by
  unfold target rate growth
  linarith only [ht.1,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

variable {z : ℝ → State} (hz : Balance z (Icc 0 600)) (hd : Clamped z (Icc 0 600))

include hz

theorem counted_deriv (t : ℝ) (ht : t ∈ Icc 0 600) :
    HasDerivWithinAt (fun s => counted (z s)) (activity (z t)) (Icc 0 600) t := by
  apply ((((hz.dG t ht).fun_add (hz.dP t ht)).fun_add (hz.dL t ht)).fun_add
    ((hz.db t ht).const_mul 0.001008)).congr_deriv
  unfold activity
  ring

include hd

/-- Integrating the line below PlsB turnover bounds the cumulative
growth loss in terms of actual turnover. -/
theorem loss (t : ℝ) (ht : t ∈ Icc 0 600) :
    growth*2.26779*t - growth*(counted (z t) - first (z 0)) ≤
      0.000346*((z t).G - (z 0).G - ((z t).W - (z 0).W)) := by
  let f := fun s => growth*2.26779*s - growth*counted (z s) -
    0.000346*((z s).G - (z s).W)
  have df (s) (hs : s ∈ Icc (0 : ℝ) 600) :
      HasDerivWithinAt f (growth*(2.26779 - activity (z s) - 0.000346*(z s).W))
        (Icc 0 600) s := by
    apply ((((hasDerivWithinAt_id s _).const_mul (growth*2.26779)).fun_sub
      ((counted_deriv hz s hs).const_mul growth)).fun_sub
      ((removal_balance hz s hs).const_mul 0.000346)).congr_deriv
    unfold State.removal
    ring
  have hq (s) (hs : s ∈ Icc (0 : ℝ) 600) :
      growth*(2.26779 - activity (z s) - 0.000346*(z s).W) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num [growth])
    unfold activity
    linarith only [affine (hz.physical s hs) (hd s hs)]
  have he := decreasing df hq t ht
  have h0 : first (z 0) ≤ counted (z 0) := by
    unfold counted
    linarith only [(hz.physical 0 (by norm_num)).b]
  unfold f at he
  linarith only [he, mul_le_mul_of_nonneg_left h0 (by norm_num [growth] : 0 ≤ growth)]

variable (hv : (z 0).W + (z 0).P + (z 0).L ≤ 2740)

include hv

theorem activity_low (t : ℝ) (ht : t ∈ Icc 0 600)
    (hu : counted (z t) - first (z 0) ≤ target t) :
    rate t < activity (z t) := by
  have hm : (z t).G - (z 0).G ≤ 2740 - (z 0).W + (counted (z t) - first (z 0)) := by
    have hx := hz.physical t ht
    unfold counted first
    linarith only [hv, hx.b, State.L_nonneg _ hx, State.P_nonneg _ hx]
  have hw : 0.000346*(z t).W ≤ 0.000346*2740 + (0.000346+growth)*target t -
      growth*2.26779*t := by
    have hh := loss hz hd t ht
    unfold growth at hh ⊢
    linarith only [hm,hh,hu]
  unfold activity
  linarith only [scalar ht, hw, affine (hz.physical t ht) (hd t ht)]

theorem first_floor (t : ℝ) (ht : t ∈ Icc 0 600) :
    target t ≤ counted (z t) - first (z 0) := by
  let f := fun s => counted (z s) - first (z 0) - target s
  have d (s) (hs : s ∈ Icc (0 : ℝ) 600) :
      HasDerivWithinAt f (activity (z s) - rate s) (Icc 0 600) s :=
    ((counted_deriv hz s hs).sub_const _).fun_sub (target_deriv s).hasDerivWithinAt
  have init : 0 ≤ f 0 := by
    unfold f counted target
    linarith only [(hz.physical 0 (by norm_num)).b]
  have rise (s) (hs : s ∈ Icc (0 : ℝ) 600) (hf : f s < 0) :
      Rising (Icc 0 600) f s := by
    unfold f at hf
    exact ⟨_, d s hs, sub_pos.mpr (activity_low hz hd hv s hs (by linarith only [hf]))⟩
  exact sub_nonneg.mp
    (one_bound (fun s hs => (d s hs).continuousWithinAt) init rise t ht)

theorem second_floor (t : ℝ) (ht : t ∈ Icc 0 600) :
    target t ≤ second (z t) - second (z 0) + 0.21 + v*(z t).c := by
  let f := fun s => second (z s) - second (z 0) + 0.21 + v*(z s).c - target s
  have d (s) (hs : s ∈ Icc (0 : ℝ) 600) :
      HasDerivWithinAt f ((z s).C + v*((z s).netC - (z s).C) - rate s) (Icc 0 600) s := by
    apply ((((((hz.dG s hs).fun_add (hz.dP s hs)).sub_const (second (z 0))).add_const
      0.21).fun_add ((hz.dc s hs).const_mul v)).fun_sub
      (target_deriv s).hasDerivWithinAt).congr_deriv
    ring
  have init : 0 ≤ f 0 := by
    unfold f v target
    linarith only [(hz.physical 0 (by norm_num)).c]
  have rise (s) (hs : s ∈ Icc (0 : ℝ) 600) (hf : f s < 0) :
      Rising (Icc 0 600) f s := by
    have hx := hz.physical s hs
    have hl : 0.2 ≤ (z s).L := by
      have hb := hx.b_le
      have hg := first_floor hz hd hv s hs
      unfold eB at hb
      unfold f second v at hf
      unfold counted first at hg
      linarith only [hb,hg,hf,hx.c,State.L_nonneg _ (hz.physical 0 (by norm_num))]
    refine ⟨_, d s hs, ?_⟩
    unfold rate
    linarith only [State.second_rate hx (hd s hs) hl, hs.2]
  exact sub_nonneg.mp
    (one_bound (fun s hs => (d s hs).continuousWithinAt) init rise t ht)

end Delivery

/-- The right side counts the sum of cumulative PlsB and PlsC turnovers,
expressed by the two balance equations. -/
theorem throughput {z : ℝ → State} (hz : Balance z (Icc 0 600)) (hd : Clamped z (Icc 0 600))
    (hv : (z 0).W + (z 0).P + (z 0).L ≤ 2740) :
    1614.92 < 2*((z 600).G - (z 0).G) + (z 600).L + 2*(z 600).P -
      ((z 0).L + 2*(z 0).P) := by
  have ht : (600 : ℝ) ∈ Icc 0 600 := by norm_num
  have h₁ := Delivery.first_floor hz hd hv 600 ht
  have h₂ := Delivery.second_floor hz hd hv 600 ht
  have hb := (hz.physical 600 ht).b_le
  have hc := (hz.physical 600 ht).c_le
  unfold eB at hb
  unfold eC at hc
  unfold Delivery.target Delivery.counted Delivery.first at h₁
  unfold Delivery.target Delivery.second v at h₂
  linarith only [h₁,h₂,hb,hc]

theorem stored {x : X} (hx : 0 ≤ x) :
    7 * ((view 0 x 0).L + 2*(view 0 x 0).P) ≤ Z₇ x := by
  let w := group lpa + group pa + group pa
  have hw (i : Species) : ((7 : ℝ) • w : X) i ≤ costWeight 1 7 i := by
    cases i <;> norm_num [w, group, coord, costWeight]
  have h : total ((7 : ℝ) • w) x ≤ Z₇ x :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hx i)
  unfold w at h
  rw [total_scale, total_add, total_add, total_group, total_group] at h
  change 7 * ((∑ i, x (lpa i)) + 2*(∑ i, x (pa i))) ≤ Z₇ x
  linarith only [h]

theorem post_supply {γ : ℝ} {pre z : ℝ → X} (hp : Phase 0 8000 pre) (h0 : pre 0 = start)
    (hz : VariantPhase γ 5 600 z) (hg : 0 ≤ γ) (he : z 0 = pre 8000)
    (hv : inventory (z 0) ≤ 2740) :
    7 * 1564.9 < malonylMade γ z 600 + 7 * externalUsed (fun _ => 5) z 600 := by
  have ht : Totals (pre 0) := h0.symm ▸ start_totals
  have hb := hz.balance hg (by norm_num)
    (he.symm ▸ hp.totals le_rfl ht 8000 (by norm_num))
  have horizon : (600 : ℝ) ∈ Icc 0 600 := by norm_num
  have hi : Z₇ (z 0) ≤
      7 * (50.00001 + (view 0 (z 0) 0).L + 2*(view 0 (z 0) 0).P) := by
    rw [he]
    exact hp.pre_cost_bound h0 (by norm_num : (8000 : ℝ) ∈ Icc 0 8000)
      (v := 1) (k := 7) (by norm_num) (by norm_num)
  have hc := hz.costPath hg (by norm_num)
  have ha : 0 ≤ longerChains z 600 := intervalIntegral.integral_nonneg horizon.1
    (fun s hs => beyond16_nonneg (hz s hs).1)
  have hh : 1614.92 < 2*(produced z 600 - produced z 0) + (view 0 (z 600) 0).L +
      2*(view 0 (z 600) 0).P - ((view 0 (z 0) 0).L + 2*(view 0 (z 0) 0).P) :=
    throughput hb (fun _ _ => rfl) hv
  rw [produced_zero] at hh
  linarith only [hc.seven horizon,hi,ha,hh,stored (hz 600 horizon).1]

/-- At zero ACC gain the model requires more than 312 times the
nominal 5 µM donor pool in signed net uptake during the window. -/
theorem post_external {pre z : ℝ → X} (hp : Phase 0 8000 pre) (h0 : pre 0 = start)
    (hz : VariantPhase 0 5 600 z) (he : z 0 = pre 8000)
    (hv : inventory (z 0) ≤ 2740) : 1564.9 < externalUsed (fun _ => 5) z 600 := by
  have hs := post_supply hp h0 hz le_rfl he hv
  have h : malonylMade 0 z 600 = 0 := by simp [malonylMade]
  linarith only [hs,h]

theorem post_net16 {pre z : ℝ → X} (hp : Phase 0 8000 pre) (h0 : pre 0 = start)
    (hz : VariantPhase 0 5 600 z) (he : z 0 = pre 8000)
    (hv : inventory (z 0) ≤ 2740) :
    312 * 5 < ∫ s in (0 : ℝ)..600, net16 5 (z s) := by
  let q := fun s => net16 5 (z s)
  have hc : ContinuousOn q (Icc 0 600) := by
    have h (i : Species) : ContinuousOn (fun s => z s i) (Icc 0 600) :=
      fun s hs => (hasDerivWithinAt_pi.mp (hz s hs).2 i).continuousWithinAt
    unfold q net16
    fun_prop
  have hc' := hz.costPath le_rfl (by norm_num)
  have d (s : ℝ) (hs : s ∈ Icc 0 600) :=
    (hc'.deriv_external hs).fun_sub (cost_integral_derivative hc hs)
  have hh := decreasing d (fun s hs =>
    sub_nonpos.mpr (external_le_net16 5 (hz s hs).1)) 600 (by norm_num)
  change externalUsed (fun _ => 5) z 600 - (∫ s in (0 : ℝ)..600, net16 5 (z s)) ≤
    externalUsed (fun _ => 5) z 0 - (∫ s in (0 : ℝ)..0, net16 5 (z s)) at hh
  rw [intervalIntegral.integral_same,
    show externalUsed (fun _ => 5) z 0 = 0 by simp [externalUsed]] at hh
  linarith only [hh,post_external hp h0 hz he hv]

end Bridge
