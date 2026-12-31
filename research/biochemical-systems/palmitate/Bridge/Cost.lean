module

public import Bridge.Trace
public import Bridge.Charges
public import Bridge.SourceOff

/-!
# What acyl supply does gross synthesis require?

In the palmitate model (doi:10.6084/m9.figshare.27302661.v1), creating
a length-16 acyl chain de novo consumes one malonyl unit at initiation
and six more in elongation. Count the units already stored in the
precursors. The excess lengths 18 and 20 do not increase that count.
An alternative bound counts only the last required elongation.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

/-- Signed net association from acyl-CoA donors. Dissociation returns
the chain to its free pool. Subsequent transfer is internal. -/
def externalRate (d : ℝ) (x : X) :=
  1000 * d * x freeB + kon * 0.05 * d * x freeC - 100 * (coaB x + coaC x)

/-- Use (v,k) = (1,7) for all malonyl units through length 16 or
(0,1) for the last unit only. PA holds two completed chains. -/
def costWeight (v k : ℝ) : X
  | mal => 1
  | a4 => v
  | a6 => 2 * v
  | a8 => 3 * v
  | a10 | u10 => 4 * v
  | a12 | u12 => 5 * v
  | a14 | u14 => 6 * v
  | a16 | a18 | u16 | u18 | u20 | b _ | c _ | lpa _ => k
  | pa _ => 2 * k
  | _ => 0

def Z₇ (x : X) := total (costWeight 1 7) x
def Z₁ (x : X) := total (costWeight 0 1) x

/-- Three elongations that start at length 16 or above. -/
def beyond16 (x : X) :=
  elongation a16 0.02 x + elongation u16 0.15 x + elongation u18 0.01 x

/-- Initiation and elongation before either branch reaches 14-ACP. -/
def through14 (x : X) :=
  initiation x + elongation a4 0.33 x + elongation a6 0.86 x +
    elongation a8 0.97 x + elongation a10 0.97 x + elongation a12 1 x +
    elongation a10 (0.97 * ratio) x + elongation u12 1 x

theorem beyond16_nonneg {x : X} (hx : 0 ≤ x) : 0 ≤ beyond16 x := by
  unfold beyond16
  repeat' apply add_nonneg
  all_goals exact (elongation_rate _ (by norm_num)).nonneg x hx

theorem through14_nonneg {x : X} (hx : 0 ≤ x) : 0 ≤ through14 x := by
  unfold through14
  repeat' apply add_nonneg
  · exact initiation_rate.nonneg x hx
  all_goals exact (elongation_rate _ (by norm_num [ratio])).nonneg x hx

theorem cost_nonneg {v k : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ k) {x : X} (hx : 0 ≤ x) :
    0 ≤ total (costWeight v k) x := by
  apply Finset.sum_nonneg
  intro i _
  refine mul_nonneg ?_ (hx i)
  cases i <;> simp only [costWeight] <;> positivity

theorem downstream_cost (d v k : ℝ) (x : X) :
    downstream d (costWeight v k) x = k * externalRate d x - 2 * k * gross x := by
  let w := costWeight v k
  have bb : (∑ i, bind (siteB i) freeB (b i) d w x) =
      k * (1000 * d * x freeB - 100 * coaB x) := by
    simp [Fin.sum_univ_succ, bind_value, siteB, association, Origin.substrates,
      Origin.level, w, costWeight, coaB]
    ring
  have bc : (∑ i, bind (siteC i) freeC (c i) d w x) =
      k * (kon * 0.05 * d * x freeC - 100 * coaC x) := by
    simp [Fin.sum_univ_succ, bind_value, siteC, association, Origin.substrates,
      Origin.level, w, costWeight, coaC]
    ring
  have hb (i : Fin 6) : transferB i w x = 0 := by
    fin_cases i <;> simp [transferB, step, siteB, Origin.returns, w, costWeight]
  have hc (i : Fin 7) (j : Fin 4) : transferC i j w x = 0 := by
    fin_cases i <;> simp [transferC, step, siteC, Origin.returns, w, costWeight, two_mul]
  have hm (i : Fin 16) : makePL i w x = -(2 * k) * synthesis x i := by
    simp [makePL, step, w, costWeight]
  have hd (i : Fin 16) : dilute i w x = 0 := by simp [dilute, step, w, costWeight]
  change downstream d w x = _
  simp only [downstream, bb, bc, hb, hc, hm, hd, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum]
  unfold externalRate gross
  ring

/-- Identity for the weighted sum of all 93 columns. -/
theorem cost_seven (d : ℝ) (x : X) :
    system d (costWeight 1 7) x =
      acc x + 7 * externalRate d x - 14 * gross x - beyond16 x := by
  rw [system, downstream_cost]
  simp [upstream, elongate, step, costWeight, beyond16]
  ring

/-- Counting only the last malonyl unit spent on each chain. -/
theorem cost_one (d : ℝ) (x : X) :
    system d (costWeight 0 1) x =
      acc x + externalRate d x - 2 * gross x - beyond16 x - through14 x := by
  rw [system, downstream_cost]
  simp [upstream, elongate, step, costWeight, beyond16, through14]
  ring

/-- Upper bound on the starting inventory from total carrier,
occupied acyl-CoA complexes, LPA and PA. -/
theorem cost_bound {x : X} (hx : 0 ≤ x) {v k : ℝ} (hk : 1 ≤ k)
    (hvk : 6 * v ≤ k) :
    total (costWeight v k) x ≤
      k * (carrier x + (coaB x + coaC x) + (∑ i, x (lpa i)) + 2 * ∑ i, x (pa i)) := by
  let w := chargeWeight 1 1 1 1 + group lpa + group pa + group pa
  have hw (i : Species) : costWeight v k i ≤ (k • w) i := by
    cases i
    case b i => fin_cases i <;> simp [costWeight, w, chargeWeight, group, coord]
    case c i => fin_cases i <;> simp [costWeight, w, chargeWeight, group, coord]
    all_goals simp [costWeight, w, chargeWeight, group, coord]
    all_goals linarith only [hk, hvk]
  calc
    _ ≤ total (k • w) x :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hx i)
    _ = _ := by
      rw [total_scale]
      simp only [w, total_add, total_group, total_charge, carrier]
      ring

theorem cost_start (v k : ℝ) : total (costWeight v k) start = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  cases i <;> simp [costWeight, start]

/-- A nonnegative 16-CoA profile with an arbitrary continuous time course.
The ACC multiplier is constant on the window. -/
structure CostPath (γ : ℝ) (d : ℝ → ℝ) (T : ℝ) (z : ℝ → X) : Prop where
  mult : 0 ≤ γ
  donor : ∀ t ∈ Icc 0 T, 0 ≤ d t
  continuous : ContinuousOn d (Icc 0 T)
  state : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧
    HasDerivWithinAt z (field (system_variant γ (d t)) (z t)) (Icc 0 T) t

variable {γ D T t : ℝ} {d : ℝ → ℝ} {z : ℝ → X}

theorem VariantPhase.costPath (hz : VariantPhase γ D T z) (hg : 0 ≤ γ) (hd : 0 ≤ D) :
    CostPath γ (fun _ => D) T z := ⟨hg, fun _ _ => hd, continuousOn_const, hz⟩

theorem Phase.costPath (hz : Phase D T z) (hd : 0 ≤ D) :
    CostPath 1 (fun _ => D) T z :=
  (variant_phase_one.mpr hz).costPath zero_le_one hd

/-- Integrated rate of production of malonyl-ACP by ACC_FabD. -/
def malonylMade (γ : ℝ) (z : ℝ → X) (t : ℝ) :=
  ∫ u in (0 : ℝ)..t, γ * acc (z u)

/-- Integrated net acyl-CoA association, counting returns negatively. -/
def externalUsed (d : ℝ → ℝ) (z : ℝ → X) (t : ℝ) :=
  ∫ u in (0 : ℝ)..t, externalRate (d u) (z u)

/-- Integrated amount of elongation beyond length 16. -/
def longerChains (z : ℝ → X) (t : ℝ) :=
  ∫ u in (0 : ℝ)..t, beyond16 (z u)

theorem cost_integral_derivative {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 T))
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ u in (0 : ℝ)..s, q u) (q t) (Icc 0 T) t := by
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right _
    (hq.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hq t ht)
  exact (hq.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable

theorem CostPath.deriv_malonyl (hz : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (malonylMade γ z) (γ * acc (z t)) (Icc 0 T) t := by
  apply cost_integral_derivative (q := fun s => γ * acc (z s)) _ ht
  intro s hs
  exact continuousWithinAt_const.mul ((acc_rate.smooth _ (hz.state s hs).1).continuousAt
    |>.comp_continuousWithinAt (hz.state s hs).2.continuousWithinAt)

theorem CostPath.deriv_external (hz : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (externalUsed d z) (externalRate (d t) (z t)) (Icc 0 T) t := by
  apply cost_integral_derivative (q := fun s => externalRate (d s) (z s)) _ ht
  have h (i : Species) : ContinuousOn (fun s => z s i) (Icc 0 T) :=
    fun s hs => (hasDerivWithinAt_pi.mp (hz.state s hs).2 i).continuousWithinAt
  have hd := hz.continuous
  unfold externalRate coaB coaC
  fun_prop

theorem CostPath.deriv_gross (hz : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (produced z) (gross (z t)) (Icc 0 T) t := by
  apply cost_integral_derivative (q := fun s => gross (z s)) _ ht
  intro s hs
  have h : ContDiffAt ℝ 1 gross (z s) := by
    apply ContDiffAt.sum
    intro i _
    have hp := smooth_coord (pa i) (z s)
    exact contDiffAt_const.mul (hp.fun_div (contDiffAt_const.add hp)
      (add_pos_of_pos_of_nonneg (by norm_num) ((hz.state s hs).1 _)).ne')
  exact h.continuousAt.comp_continuousWithinAt (hz.state s hs).2.continuousWithinAt

theorem CostPath.deriv_longer (hz : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (longerChains z) (beyond16 (z t)) (Icc 0 T) t := by
  apply cost_integral_derivative (q := fun s => beyond16 (z s)) _ ht
  intro s hs
  have h : ContDiffAt ℝ 1 beyond16 (z s) := by
    unfold beyond16
    repeat' apply ContDiffAt.add
    all_goals exact (elongation_rate _ (by norm_num)).smooth _ (hz.state s hs).1
  exact h.continuousAt.comp_continuousWithinAt (hz.state s hs).2.continuousWithinAt

/-- Exact integrated balance. Each converted PA accounts for fourteen
malonyl units, each net imported chain for seven. -/
theorem CostPath.seven (hz : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    Z₇ (z t) + 14 * produced z t + longerChains z t =
      Z₇ (z 0) + malonylMade γ z t + 7 * externalUsed d z t := by
  let f (s : ℝ) := Z₇ (z s) + 14 * produced z s + longerChains z s -
    (malonylMade γ z s + 7 * externalUsed d z s)
  have der (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt f 0 (Icc 0 T) s := by
    have h := (variant_regular hz.mult (hz.donor s hs)).deriv_total
      (hz.state s hs).2 (costWeight 1 7)
    have ha : accColumn (costWeight 1 7) (z s) = acc (z s) := by
      simp [accColumn, step, costWeight]
    rw [system_variant, cost_seven, ha] at h
    exact (((h.add ((hz.deriv_gross hs).const_mul 14)).add (hz.deriv_longer hs)).sub
        ((hz.deriv_malonyl hs).add ((hz.deriv_external hs).const_mul 7))).congr_deriv
      (by ring)
  have eq : f t = f 0 := le_antisymm (decreasing der (fun _ _ => le_rfl) t ht)
    (neg_le_neg_iff.mp (decreasing (fun s hs => (der s hs).neg)
      (fun _ _ => by norm_num) t ht))
  have h0 : f 0 = Z₇ (z 0) := by
    simp [f, produced_zero, longerChains, malonylMade, externalUsed]
  unfold f at eq h0
  linarith only [eq, h0]

/-- At least this much ACC throughput plus net imported supply is
necessary, even if all malonyl inventory is spent. -/
theorem CostPath.requirement (hz : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    14 * produced z t ≤ Z₇ (z 0) + malonylMade γ z t + 7 * externalUsed d z t := by
  have ha : 0 ≤ longerChains z t := by
    apply intervalIntegral.integral_nonneg ht.1
    exact fun s hs => beyond16_nonneg (hz.state s ⟨hs.1, hs.2.trans ht.2⟩).1
  have hb : 0 ≤ Z₇ (z t) := cost_nonneg (by norm_num) (by norm_num) (hz.state t ht).1
  linarith only [hz.seven ht, ha, hb]

/-- A second estimate often stronger at a low ACC rate. The omitted
earlier and later elongations have nonnegative rates. -/
theorem CostPath.one (hz : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    Z₁ (z t) + 2 * produced z t ≤ Z₁ (z 0) + malonylMade γ z t + externalUsed d z t := by
  let f (s : ℝ) := Z₁ (z s) + 2 * produced z s -
    (malonylMade γ z s + externalUsed d z s)
  have der (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt f (-(beyond16 (z s) + through14 (z s))) (Icc 0 T) s := by
    have h := (variant_regular hz.mult (hz.donor s hs)).deriv_total
      (hz.state s hs).2 (costWeight 0 1)
    have ha : accColumn (costWeight 0 1) (z s) = acc (z s) := by
      simp [accColumn, step, costWeight]
    rw [system_variant, cost_one, ha] at h
    exact ((h.add ((hz.deriv_gross hs).const_mul 2)).sub
      ((hz.deriv_malonyl hs).add (hz.deriv_external hs))).congr_deriv (by ring)
  have le := decreasing der (fun s hs =>
    neg_nonpos.mpr (add_nonneg (beyond16_nonneg (hz.state s hs).1)
      (through14_nonneg (hz.state s hs).1))) t ht
  have h0 : f 0 = Z₁ (z 0) := by
    simp [f, produced_zero, malonylMade, externalUsed]
  unfold f at le h0
  linarith only [le, h0]

/-- The deposited initial state has empty precursor storage.
No free or bound acyl-CoA is present during the first phase. -/
theorem Phase.pre_cost (hz : Phase 0 T z) (hs : z 0 = start) (ht : t ∈ Icc 0 T) :
    Z₇ (z t) + 14 * produced z t + longerChains z t = malonylMade 1 z t := by
  have he : externalUsed (fun _ => 0) z t = 0 := by
    have hr (s : ℝ) (hu : s ∈ uIcc 0 t) : externalRate 0 (z s) = 0 := by
      have h := hz.noCoA hs (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht hu)
      simp [externalRate, coaB, coaC, h.b4, h.b5, h.c4, h.c5, h.c6]
    unfold externalUsed
    rw [intervalIntegral.integral_congr (g := fun _ => 0) hr]
    simp
  have h := (hz.costPath le_rfl).seven ht
  simpa only [hs, Z₇, cost_start, he, mul_zero, zero_add, add_zero] using h

/-- Cost identity from the initial particle counts through the event and
the entire ten-minute window, with no numerical state assumption. -/
theorem Run.cost {pre post : ℝ → X} (h : Run pre post) :
    Z₇ (post 600) + 14 * (produced pre 8000 + produced post 600) +
        longerChains pre 8000 + longerChains post 600 =
      malonylMade 1 pre 8000 + malonylMade 1 post 600 +
        7 * externalUsed (fun _ => 5) post 600 := by
  have a := h.before.pre_cost h.initial (by norm_num : (8000 : ℝ) ∈ Icc 0 8000)
  have b := (h.after.costPath (by norm_num)).seven (by norm_num : (600 : ℝ) ∈ Icc 0 600)
  rw [h.event] at b
  linarith only [a, b]

/-- Net binding from free 16-CoA, with precisely the two corresponding
dissociation terms. -/
def net16 (d : ℝ) (x : X) :=
  1000 * d * x freeB + kon * 0.05 * d * x freeC - 100 * (x (b 4) + x (c 4))

/-- The non-palmitate acyl-CoA concentrations are zero. Any pre-existing
complexes of those donors can only lower total signed external use. -/
theorem external_le_net16 (D : ℝ) {x : X} (hx : 0 ≤ x) :
    externalRate D x ≤ net16 D x := by
  unfold externalRate net16 coaB coaC
  have hp (i : Species) : 0 ≤ x i := hx i
  linarith only [hp (b 5), hp (c 5), hp (c 6)]

/-- A specific alternative to the fixed donor. Track the free 16-CoA
concentration as an extra coordinate with no other inflow or outflow.
The endogenous pathway is retained, subject to the given multiplier. -/
structure Reserve (γ T : ℝ) (d : ℝ → ℝ) (z : ℝ → X) : Prop extends CostPath γ d T z where
  free : ∀ t ∈ Icc 0 T, HasDerivWithinAt d (-net16 (d t) (z t)) (Icc 0 T) t

theorem Reserve.external_limit (h : Reserve γ T d z) (ht : t ∈ Icc 0 T) :
    externalUsed d z t ≤ d 0 := by
  have der (s : ℝ) (hs : s ∈ Icc 0 T) := (h.free s hs).add (h.deriv_external hs)
  have he := decreasing der (fun s hs =>
    by linarith only [external_le_net16 (d s) (h.state s hs).1]) t ht
  change d t + externalUsed d z t ≤ d 0 + externalUsed d z 0 at he
  rw [show externalUsed d z 0 = 0 by simp [externalUsed]] at he
  linarith only [he, h.donor t ht]

/-- At zero ACC, a finite external supply and the last-step inventory
give an absolute production ceiling for every duration. -/
theorem Reserve.stopped (h : Reserve 0 T d z) (ht : t ∈ Icc 0 T) :
    2 * produced z t ≤ Z₁ (z 0) + d 0 := by
  have hn : 0 ≤ Z₁ (z t) := cost_nonneg (by norm_num) (by norm_num) (h.state t ht).1
  have hm : malonylMade 0 z t = 0 := by simp [malonylMade]
  linarith only [h.one ht, h.external_limit ht, hn, hm]

/-- Conversely, sustained production at zero ACC requires a large
external supply, even though no input floor is prescribed. -/
theorem VariantPhase.external_requirement (h : VariantPhase 0 D T z)
    (hd : 0 ≤ D) (ht : t ∈ Icc 0 T) :
    2 * produced z t - Z₁ (z 0) ≤ externalUsed (fun _ => D) z t := by
  have hn : 0 ≤ Z₁ (z t) := cost_nonneg (by norm_num) (by norm_num) (h t ht).1
  have hm : malonylMade 0 z t = 0 := by simp [malonylMade]
  linarith only [(h.costPath le_rfl hd).one ht, hn, hm]

/-- Before the event, every long-chain precursor carried by either
enzyme is also part of the conserved ACP pool. -/
theorem Phase.pre_cost_bound (h : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T)
    {v k : ℝ} (hk : 1 ≤ k) (hvk : 6 * v ≤ k) :
    total (costWeight v k) (z t) ≤
      k * (50.00001 + (∑ i, z t (lpa i)) + 2 * ∑ i, z t (pa i)) := by
  have hc := cost_bound (h t ht).1 hk hvk
  have hn := h.noCoA h0 ht
  rw [h.carrier_const le_rfl ht, h0, carrier_start, coaB, coaC, hn.b4, hn.b5,
    hn.c4, hn.c5, hn.c6] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hk)
  linarith

variable {pre : ℝ → X}

/-- A necessary cost from the stored start if the post-event supply is
finite. No assay, warm-up estimate or convergence assumption is used. -/
theorem Reserve.from_event (h : Reserve γ T d z) (hp : Phase 0 8000 pre)
    (h0 : pre 0 = start) (he : z 0 = pre 8000) (ht : t ∈ Icc 0 T) :
    14 * produced z t ≤ malonylMade γ z t +
      7 * (50.00001 + (∑ i, z 0 (lpa i)) + 2 * (∑ i, z 0 (pa i)) + d 0) := by
  have hb : Z₇ (z 0) ≤ 7 * (50.00001 + (∑ i, z 0 (lpa i)) + 2 * ∑ i, z 0 (pa i)) := by
    rw [he]
    exact hp.pre_cost_bound h0 (by norm_num) (by norm_num) (by norm_num)
  linarith only [h.requirement ht, h.external_limit ht, hb]

/-- Under the indicated initial precursor ceilings a 5 µM reserve
requires substantial cumulative ACC flux to support 841.8 µM of PL.
The deposit itself uses the fixed donor instead of this reserve. -/
theorem finite_reserve_acc (h : Reserve γ 600 d z) (hp : Phase 0 8000 pre)
    (h0 : pre 0 = start) (he : z 0 = pre 8000) (hd : d 0 = 5)
    (hl : (∑ i, z 0 (lpa i)) ≤ 1) (ha : (∑ i, z 0 (pa i)) ≤ 27)
    (hg : 841.8 ≤ produced z 600) :
    11015.19 < malonylMade γ z 600 := by
  have hm := h.from_event hp h0 he (by norm_num : (600 : ℝ) ∈ Icc 0 600)
  linarith only [hm, hd, hl, ha, hg]

/-! ## The alternative reservoir defines a well-posed model

Use one additional coordinate for free 16-CoA. Its two association
terms can be quadratic but only decrease the sum of all coordinates.
-/

namespace Reserve

abbrev Y := Option Species → ℝ

def speciesPart (y : Y) : X := fun i => y (some i)

def together (D : ℝ) (x : X) : Y
  | none => D
  | some i => x i

def rhs (γ : ℝ) (y : Y) : Y :=
  together (-net16 (y none) (speciesPart y))
    (field (system_variant γ (y none)) (speciesPart y))

/-- The two incoming binding terms are the only dependence on the
free donor level in the original coordinates. -/
theorem affine (γ D : ℝ) (w x : X) :
    system_variant γ D w x = system_variant γ 0 w x +
      (w (b 4) - w freeB) * (1000 * D * x freeB) +
      (w (c 4) - w freeC) * (kon * 0.05 * D * x freeC) := by
  have hb : (∑ i, bind (siteB i) freeB (b i) D w x) =
      (∑ i, bind (siteB i) freeB (b i) 0 w x) +
        (w (b 4) - w freeB) * (1000 * D * x freeB) := by
    simp [Fin.sum_univ_succ, bind_value, siteB, association, Origin.substrates, Origin.level]
    ring
  have hc : (∑ i, bind (siteC i) freeC (c i) D w x) =
      (∑ i, bind (siteC i) freeC (c i) 0 w x) +
        (w (c 4) - w freeC) * (kon * 0.05 * D * x freeC) := by
    simp [Fin.sum_univ_succ, bind_value, siteC, association, Origin.substrates, Origin.level]
    ring
  unfold system_variant system downstream
  rw [hb, hc]
  ring

theorem smooth (hg : 0 ≤ γ) (y : Y) (hy : 0 ≤ y) : ContDiffAt ℝ 1 (rhs γ) y := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none =>
    change ContDiffAt ℝ 1 (fun u : Y => -net16 (u none) (speciesPart u)) y
    unfold net16 speciesPart
    fun_prop
  | some i =>
    have h : ContDiffAt ℝ 1 speciesPart y := by unfold speciesPart; fun_prop
    have hc := (variant_regular hg (le_refl 0)).smooth (coord i) (speciesPart y)
      (fun j => hy (some j))
    change ContDiffAt ℝ 1 (fun u : Y =>
      system_variant γ (u none) (coord i) (speciesPart u)) y
    conv in system_variant γ _ _ _ => rw [affine]
    apply ContDiffAt.add
    · apply ContDiffAt.add
      · exact hc.comp y h
      · unfold speciesPart
        fun_prop
    · unfold speciesPart
      fun_prop

theorem inward (hg : 0 ≤ γ) (y : Y) (hy : 0 ≤ y) (i : Option Species)
    (hi : y i = 0) : 0 ≤ rhs γ y i := by
  cases i with
  | none =>
    change 0 ≤ -net16 (y none) (speciesPart y)
    simp only [net16, hi, mul_zero, zero_mul, zero_add, zero_sub, neg_neg]
    exact mul_nonneg (by norm_num) (add_nonneg (hy _) (hy _))
  | some i =>
    exact (variant_regular hg (hy none)).inward (speciesPart y)
      (fun j => hy (some j)) i hi

theorem growth_bound (hg : 0 ≤ γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Y, 0 ≤ y →
      ∑ i, rhs γ y i ≤ K * (1 + ∑ i, y i) := by
  obtain ⟨K, hK, bound⟩ := (variant_regular hg (le_refl 0)).growth
  refine ⟨K + 200, by positivity, ?_⟩
  intro y hy
  let x := speciesPart y
  have hx : 0 ≤ x := fun i => hy (some i)
  have hd : 0 ≤ y none := hy none
  have he : (∑ i, rhs γ y (some i)) = system_variant γ 0 1 x := by
    change (∑ i, system_variant γ (y none) (coord i) x) = _
    have h := (variant_regular hg hd).project 1 x
    rw [affine γ (y none) 1 x] at h
    simpa [total] using h
  have small (i : Species) : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  have hb : 0 ≤ 1000 * y none * x freeB := mul_nonneg (by positivity) (hx _)
  have hc : 0 ≤ kon * 0.05 * y none * x freeC :=
    mul_nonneg (mul_nonneg (by norm_num [kon]) hd) (hx _)
  rw [Fintype.sum_option, he, Fintype.sum_option]
  change -net16 (y none) x + system_variant γ 0 1 x ≤
    (K + 200) * (1 + (y none + ∑ i, x i))
  unfold net16
  linarith only [hb, hc, bound x hx, small (b 4), small (c 4), hd, mul_nonneg hK hd]

end Reserve

/-- The extra donor equation and the 69 equations are solved together.
No choice of an external time course is needed in this model. -/
theorem reserve_exists (hg : 0 ≤ γ) (hd : 0 ≤ D) {x : X} (hx : 0 ≤ x) (hT : 0 ≤ T) :
    ∃ d z, d 0 = D ∧ z 0 = x ∧ Reserve γ T d z := by
  obtain ⟨K, hK, hb⟩ := Reserve.growth_bound hg
  have h0 : 0 ≤ Reserve.together D x := by
    intro i
    cases i with
    | none => exact hd
    | some i => exact hx i
  obtain ⟨y, hy0, hy⟩ := nonnegative_exists (w := 1) (Reserve.smooth hg)
    (Reserve.inward hg) (fun _ => le_rfl) hK
    (by simpa only [Pi.one_apply, one_mul] using hb) h0 hT
  let d (s : ℝ) := y s none
  let z (s : ℝ) := Reserve.speciesPart (y s)
  have der (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt d (-net16 (d s) (z s)) (Icc 0 T) s :=
    hasDerivWithinAt_pi.mp (hy s hs).2 none
  refine ⟨d, z, congrFun hy0 none, congrArg Reserve.speciesPart hy0,
    ⟨⟨hg, fun s hs => (hy s hs).1 none, fun s hs => (der s hs).continuousWithinAt,
      ?_⟩, der⟩⟩
  intro s hs
  exact ⟨fun i => (hy s hs).1 (some i),
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mp (hy s hs).2 (some i)⟩

theorem Reserve.joint (h : Reserve γ T d z) (s : ℝ) (hs : s ∈ Icc 0 T) :
    0 ≤ together (d s) (z s) ∧ HasDerivWithinAt (fun u => together (d u) (z u))
      (rhs γ (together (d s) (z s))) (Icc 0 T) s := by
  constructor
  · intro i
    cases i with
    | none => exact h.donor s hs
    | some i => exact (h.state s hs).1 i
  · apply hasDerivWithinAt_pi.mpr
    intro i
    cases i with
    | none => exact h.free s hs
    | some i => exact hasDerivWithinAt_pi.mp (h.state s hs).2 i

theorem Reserve.unique {e : ℝ → ℝ} {y : ℝ → X} (h : Reserve γ T d z)
    (k : Reserve γ T e y) (hd : d 0 = e 0) (hz : z 0 = y 0) :
    EqOn d e (Icc 0 T) ∧ EqOn z y (Icc 0 T) := by
  have he := nonnegative_unique (smooth h.mult) h.joint k.joint (by rw [hd, hz])
  exact ⟨fun _ ht => congrFun (he ht) none,
    fun _ ht => congrArg speciesPart (he ht)⟩

/-! ## Inference from three samples of the assigned removal flux

Even without an upper bound on the initial LPA pool, each additional
PA requires a second donor. Bound how much of the gross production
could have come from PA already present at the event.
-/

theorem Z₇_lower {x : X} (hx : 0 ≤ x) :
    7 * ((view 0 x 0).L + (view 0 x 0).P) ≤ Z₇ x := by
  have hw (i : Species) : ((7 : ℝ) • (group lpa + group pa) : X) i ≤ costWeight 1 7 i := by
    cases i <;> norm_num [group, coord, costWeight]
  have h : total ((7 : ℝ) • (group lpa + group pa)) x ≤ Z₇ x :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hx i)
  rw [total_scale, total_add, total_group, total_group] at h
  exact h

theorem CostPath.pool_derivatives (h : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => (view 0 (z s) 0).P + produced z s)
      (view 0 (z t) 0).C (Icc 0 T) t ∧
    HasDerivWithinAt
      (fun s => (view 0 (z s) 0).L + ((view 0 (z s) 0).P + produced z s))
      (view 0 (z t) 0).B (Icc 0 T) t ∧
    HasDerivWithinAt (fun s => stock (z s)) (gross (z t) - growth * stock (z t))
      (Icc 0 T) t := by
  have hd := (variant_regular h.mult (h.donor t ht)).deriv_total (h.state t ht).2
  have hp := hd (group pa)
  have hl := hd (group lpa)
  have hw := hd (group pl)
  rw [variant_unchanged _ _ _ _ (by simp [group, coord]), drift_P _ 0] at hp
  rw [variant_unchanged _ _ _ _ (by simp [group, coord]), drift_L _ 0] at hl
  rw [variant_unchanged _ _ _ _ (by simp [group, coord]), drift_W _ 0] at hw
  simp only [total_group] at hp hl hw
  have e : gross (z t) = (view (d t) (z t) 0).J := rfl
  have hpg := hp.add (h.deriv_gross ht)
  rw [e, sub_add_cancel] at hpg
  exact ⟨hpg, (hl.add hpg).congr_deriv (sub_add_cancel _ _), hw⟩

theorem gross_nonnegative {x : X} (hx : 0 ≤ x) : 0 ≤ gross x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num [vmax])
    (div_nonneg (hx _) (add_nonneg (by norm_num) (hx _)))

/-- The factor 7 counts only the second donor, so no LPA estimate
is necessary. A PA estimate at any earlier time suffices. -/
theorem CostPath.second_donor (h : CostPath γ d T z) (hp : Phase 0 8000 pre)
    (h0 : pre 0 = start) (he : z 0 = pre 8000) (ht : t ∈ Icc 0 T) :
    7 * (produced z T - produced z t) ≤ malonylMade γ z T + 7 * externalUsed d z T +
        7 * (50.00001 + (view 0 (z t) 0).P) := by
  have hT := right_mem_Icc.mpr (ht.1.trans ht.2)
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ (view 0 (z s) 0).B :=
    mul_nonneg (feedback_nonnegative (h.state s hs).1)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ => (h.state s hs).1 (b i))
  have hc (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ (view 0 (z s) 0).C := by
    have hn (i : Species) : 0 ≤ z s i := (h.state s hs).1 i
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by norm_num [kC])
        (Finset.sum_nonneg (s := Finset.univ) fun j _ => hn (c j)))
        (div_nonneg (hn (lpa i)) (add_nonneg (by norm_num [km]) (hn (lpa i))))
  have hb' := neg_le_neg_iff.mp (decreasing
    (fun s hs => (h.pool_derivatives hs).2.1.neg) (fun s hs => neg_nonpos.mpr (hb s hs)) T hT)
  have hc' := neg_le_neg_iff.mp (decreasing
    (fun s hs => (h.pool_derivatives hs).1.neg) (fun s hs => neg_nonpos.mpr (hc s hs)) t ht)
  have hi : Z₇ (z 0) ≤ 7 * (50.00001 + (view 0 (z 0) 0).L + 2 * (view 0 (z 0) 0).P) := by
    rw [he]
    exact hp.pre_cost_bound h0 (by norm_num) (by norm_num) (by norm_num)
  have hn : 0 ≤ longerChains z T :=
    intervalIntegral.integral_nonneg hT.1 fun s hs => beyond16_nonneg (h.state s hs).1
  linarith only [hb', hc', hi, hn, produced_zero z, h.seven hT, Z₇_lower (h.state T hT).1]

/-- If PA stays high for 180 seconds, the saturation law forces
the removal readout above 1.46, even from the smallest allowed start. -/
theorem CostPath.first_samples (h : CostPath γ d 600 z)
    (h₀ : 1.42 ≤ growth * stock (z 0)) (h₁ : growth * stock (z 180) ≤ 1.46) :
    ∃ t ∈ Icc (0 : ℝ) 180, (view 0 (z t) 0).P < 116 := by
  by_contra! hbig
  have sub : Icc (0 : ℝ) 180 ⊆ Icc (0 : ℝ) 600 := Icc_subset_Icc_right (by norm_num)
  let f (s : ℝ) := stock (z s) - 0.375 * s
  have hd (s : ℝ) (hs : s ∈ Icc 0 180) :
      HasDerivWithinAt f (gross (z s) - growth * stock (z s) - 0.375) (Icc 0 180) s :=
    (((h.pool_derivatives (sub hs)).2.2.mono sub).sub
      ((hasDerivWithinAt_id s _).const_mul 0.375)).congr_deriv (by ring)
  have hi : 2366 ≤ f 0 := by
    unfold f
    unfold growth at h₀
    linarith only [h₀]
  have up (s : ℝ) (hs : s ∈ Icc 0 180) (hf : f s < 2366) : Rising (Icc 0 180) f s := by
    have hg : 1.84 < gross (z s) := by
      have hh := sum_saturation (fun i => z s (pa i))
        (fun i => (h.state s (sub hs)).1 (pa i))
        (K := 10) (V := vmax) (by norm_num) (by norm_num [vmax])
      apply lt_of_lt_of_le _ hh
      have hp : 116 ≤ ∑ i, z s (pa i) := hbig s hs
      rw [← mul_div_assoc, lt_div_iff₀ (by linarith only [hp])]
      unfold vmax
      linarith only [hp]
    refine ⟨_, hd s hs, ?_⟩
    unfold f at hf
    unfold growth
    linarith only [hs.2, hf, hg]
  have hw := one_bound (fun s hs => (hd s hs).continuousWithinAt) hi up 180 (by norm_num)
  unfold f at hw
  unfold growth at h₁
  linarith only [hw, h₁]

/-- After discounting the stock already present, the increase is
bounded by gross synthesis on the same interval. -/
theorem CostPath.retention (h : CostPath γ d T z) (ht : t ∈ Icc 0 T) :
    stock (z T) - (produced z T - produced z t) ≤
      Real.exp (-(growth * (T - t))) * stock (z t) := by
  let m (s : ℝ) := Real.exp (growth * (s - T))
  let f (s : ℝ) := m s * stock (z s) - produced z s
  have sub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
  have der (s : ℝ) (hs : s ∈ Icc t T) :
      HasDerivWithinAt f ((m s - 1) * gross (z s)) (Icc t T) s := by
    have hm : HasDerivWithinAt m (m s * growth) (Icc t T) s :=
      ((((hasDerivWithinAt_id s _).sub_const T).const_mul growth).exp).congr_deriv
        (by simp [m])
    exact ((hm.mul ((h.pool_derivatives (sub hs)).2.2.mono sub)).sub
      ((h.deriv_gross (sub hs)).mono sub)).congr_deriv (by ring)
  have hn (s : ℝ) (hs : s ∈ Icc t T) : (m s - 1) * gross (z s) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (gross_nonnegative (h.state s (sub hs)).1)
    exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num [growth]) (sub_nonpos.mpr hs.2)))
  have he := decreasing der hn T (right_mem_Icc.mpr ht.2)
  have hm : m T = 1 := by simp [m]
  have hm' : m t = Real.exp (-(growth * (T - t))) := by unfold m; congr 1; ring
  unfold f at he
  rw [hm, hm'] at he
  linarith only [he]

/-- At most 0.778 of the initial stock survives after 420 seconds.
The exponential estimate uses the first four terms of its series. -/
theorem retention420 :
    Real.exp (-(growth * (600 - 180))) ≤ 0.778 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have he := Real.sum_le_exp_of_nonneg
    (by norm_num [growth] : 0 ≤ growth * (600 - 180)) 4
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 0.778))
  norm_num [Finset.sum_range_succ, Nat.factorial, growth]

/-- Three one-sided samples of the model's removal flux imply a
positive lower bound on cumulative supply in malonyl equivalents.
Time starts at the donor event. No LPA or PA measurements, steady
state or upper bound on PlsB turnover occur in the hypotheses. -/
theorem CostPath.three_samples (h : CostPath γ d 600 z) (hp : Phase 0 8000 pre)
    (h0 : pre 0 = start) (he : z 0 = pre 8000)
    (h₀ : 1.42 ≤ growth * stock (z 0)) (h₁ : growth * stock (z 180) ≤ 1.46)
    (h₂ : 1.42 ≤ growth * stock (z 600)) :
    2152.7 < malonylMade γ z 600 + 7 * externalUsed d z 600 := by
  obtain ⟨s, hs, hps⟩ := h.first_samples h₀ h₁
  have sub : Icc s 180 ⊆ Icc (0 : ℝ) 600 := Icc_subset_Icc hs.1 (by norm_num)
  have hg := neg_le_neg_iff.mp (decreasing
    (fun u hu => ((h.deriv_gross (sub hu)).mono sub).neg)
    (fun u hu => neg_nonpos.mpr (gross_nonnegative (h.state u (sub hu)).1))
    180 (right_mem_Icc.mpr hs.2))
  have hs₀ := sub (left_mem_Icc.mpr hs.2)
  have ht := sub (right_mem_Icc.mpr hs.2)
  have hr := (h.retention ht).trans (mul_le_mul_of_nonneg_right retention420
    (stock_nonneg (h.state 180 ht).1))
  have hc := h.second_donor hp h0 he hs₀
  unfold growth at h₁ h₂
  linarith only [hg, hps, hr, hc, h₁, h₂]

/-- With a finite reserve these samples exclude post-event arrest
of ACC_FabD. The bound is cumulative, with no pointwise lower rate. -/
theorem Reserve.three_samples (h : Reserve γ 600 d z) (hp : Phase 0 8000 pre)
    (h0 : pre 0 = start) (he : z 0 = pre 8000) (hd : d 0 = 5)
    (h₀ : 1.42 ≤ growth * stock (z 0)) (h₁ : growth * stock (z 180) ≤ 1.46)
    (h₂ : 1.42 ≤ growth * stock (z 600)) :
    2117.7 < malonylMade γ z 600 := by
  have hs := h.toCostPath.three_samples hp h0 he h₀ h₁ h₂
  have hu := h.external_limit (by norm_num : (600 : ℝ) ∈ Icc 0 600)
  linarith only [hs, hu, hd]

/-- With the donor held fixed and ACC_FabD stopped, the same
samples would instead imply substantial supply from the donor. -/
theorem VariantPhase.three_samples (h : VariantPhase 0 5 600 z) (hp : Phase 0 8000 pre)
    (h0 : pre 0 = start) (he : z 0 = pre 8000)
    (h₀ : 1.42 ≤ growth * stock (z 0)) (h₁ : growth * stock (z 180) ≤ 1.46)
    (h₂ : 1.42 ≤ growth * stock (z 600)) :
    307.5 < externalUsed (fun _ => 5) z 600 := by
  have hs := (h.costPath le_rfl (by norm_num)).three_samples hp h0 he h₀ h₁ h₂
  have hm : malonylMade 0 z 600 = 0 := by simp [malonylMade]
  linarith only [hs, hm]

end Bridge
