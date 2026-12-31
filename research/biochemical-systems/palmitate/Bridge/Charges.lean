module

public import Bridge.Derivatives

/-!
# Carrier accounting and the two branches of fatty acid synthesis

S and U count saturated and unsaturated ACP from length twelve onward,
including occupied enzymes. They do not include CoA complexes. The fluxes
Bs, Bu, Ds and Du classify enzyme turnover by the donor, irrespective of
the LPA species receiving the chain.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

def boundBs (x : X) := x (b 0) + x (b 2)
def boundBu (x : X) := x (b 1) + x (b 3)
def boundDs (x : X) := x (c 0)
def boundDu (x : X) := x (c 1) + x (c 2) + x (c 3)

def coaB (x : X) := x (b 4) + x (b 5)
def coaC (x : X) := x (c 4) + x (c 5) + x (c 6)

def baseACP (x : X) := x acp + x mal + x a4 + x a6 + x a8 + x a10 + x u10
def S (x : X) := x a12 + x a14 + x a16 + x a18 + boundBs x + boundDs x
def U (x : X) := x u12 + x u14 + x u16 + x u18 + x u20 + boundBu x + boundDu x
def carrier (x : X) := baseACP x + S x + U x

def transferRate (x : X) := ∑ j, conversion x j
def Bs (x : X) := feedback x * boundBs x
def Bu (x : X) := feedback x * boundBu x
def Ds (x : X) := transferRate x * boundDs x
def Du (x : X) := transferRate x * boundDu x

/-- Weights on short ACP, saturated chains, unsaturated chains and
CoA-loaded enzymes, in that order. -/
def chargeWeight (e s u v : ℝ) : X
  | acp | mal | a4 | a6 | a8 | a10 | u10 => e
  | a12 | a14 | a16 | a18 => s
  | u12 | u14 | u16 | u18 | u20 => u
  | b i => ![s, u, s, u, v, v] i
  | c i => ![s, u, u, u, v, v, v] i
  | _ => 0

theorem charge_limit {x : X} (hx : 0 ≤ x) : S x + U x ≤ carrier x := by
  have he : 0 ≤ baseACP x :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (hx acp) (hx mal)) (hx a4)) (hx a6)) (hx a8)) (hx a10)) (hx u10)
  unfold carrier
  linarith only [he]

theorem total_scale (a : ℝ) (w x : X) : total (a • w) x = a * total w x := by
  simp [total, Finset.mul_sum, mul_assoc]

theorem total_charge (e s u v : ℝ) (x : X) :
    total (chargeWeight e s u v) x =
      e * baseACP x + s * S x + u * U x + v * (coaB x + coaC x) := by
  have hw : chargeWeight e s u v =
      e • (coord acp + coord mal + coord a4 + coord a6 + coord a8 + coord a10 + coord u10) +
      s • (coord a12 + coord a14 + coord a16 + coord a18 +
        (coord (b 0) + coord (b 2)) + coord (c 0)) +
      u • (coord u12 + coord u14 + coord u16 + coord u18 + coord u20 +
        (coord (b 1) + coord (b 3)) + (coord (c 1) + coord (c 2) + coord (c 3))) +
      v • ((coord (b 4) + coord (b 5)) + (coord (c 4) + coord (c 5) + coord (c 6))) := by
    funext j
    cases j
    case b i => fin_cases i <;> simp [chargeWeight, coord]
    case c i => fin_cases i <;> simp [chargeWeight, coord]
    all_goals simp [chargeWeight, coord]
  rw [hw]
  simp only [total_add, total_scale, total_coord]
  rfl

/-- Net inflow to CoA-loaded complexes. A zero external concentration
leaves only the nonpositive terms for dissociation and turnover. -/
def coaNet (d : ℝ) (x : X) :=
  1000 * d * x freeB + kon * 0.05 * d * x freeC -
    (100 + feedback x) * coaB x - (100 + transferRate x) * coaC x

theorem downstream_charges (d e s u v : ℝ) (x : X) :
    downstream d (chargeWeight e s u v) x =
      (e - s) * (Bs x + Ds x) + (e - u) * (Bu x + Du x) + v * coaNet d x := by
  let w := chargeWeight e s u v
  have hc (i : Fin 7) : ∑ j, transferC i j w x =
      (((siteC i).src.returns.map w).sum - w (c i)) * (transferRate x * x (c i)) := by
    simp [transferC, step, transferRate, w, chargeWeight, Finset.sum_mul, Finset.mul_sum]
  have hm (i : Fin 16) : makePL i w x = 0 := by simp [makePL, step, w, chargeWeight]
  have hd (i : Fin 16) : dilute i w x = 0 := by simp [dilute, step, w, chargeWeight]
  change downstream d w x = _
  simp only [downstream, hc, hm, hd, Finset.sum_const_zero, add_zero, bind_value]
  simp [Fin.sum_univ_succ, transferB, step, w, chargeWeight, siteB, siteC, association,
    Origin.substrates, Origin.returns, Origin.level, Bs, Ds, Bu, Du, boundBs, boundBu,
    boundDs, boundDu, coaNet, coaB, coaC]
  ring

theorem feedback_nonnegative {x : X} (hx : 0 ≤ x) : 0 ≤ feedback x :=
  div_nonneg (by norm_num [kB, ki]) (add_nonneg (by norm_num [ki]) (stock_nonneg hx))

theorem transferRate_nonneg {x : X} (hx : 0 ≤ x) : 0 ≤ transferRate x :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (by norm_num [kC]) (div_nonneg (hx (lpa j))
      (add_nonneg (by norm_num [km]) (hx (lpa j))))

theorem coaNet_nonpos {x : X} (hx : 0 ≤ x) : coaNet 0 x ≤ 0 := by
  have hb : 0 ≤ coaB x := add_nonneg (hx _) (hx _)
  have hc : 0 ≤ coaC x := add_nonneg (add_nonneg (hx _) (hx _)) (hx _)
  have lb := mul_nonneg (add_nonneg (show (0 : ℝ) ≤ 100 by norm_num) (feedback_nonnegative hx)) hb
  have lc := mul_nonneg (add_nonneg (show (0 : ℝ) ≤ 100 by norm_num) (transferRate_nonneg hx)) hc
  unfold coaNet
  linarith only [lb, lc]

theorem carrier_start : carrier start = 3011070380000000000 / 60221407599999999 := by
  simp [carrier, S, U, baseACP, boundBs, boundBu, boundDs, boundDu, start]

variable {d T : ℝ} {z : ℝ → X} {I : Set ℝ} {t : ℝ}

/-- The carrier count is conserved for any nonnegative fixed 16-CoA level. -/
theorem Phase.carrier_const (hz : Phase d T z) (hd : 0 ≤ d)
    (ht : t ∈ Icc 0 T) : carrier (z t) = carrier (z 0) := by
  have hc (x : X) : system d (chargeWeight 1 1 1 0) x = 0 := by
    rw [system, upstream_carrier _ _ (by intro i hi; cases i <;> first | exact hi.elim | rfl),
      downstream_charges]
    ring
  simpa [total_charge, carrier] using hz.conserved hd _ hc t ht

/-- The initial free ACP count bounds both branch pools together. -/
theorem Phase.branch_limit (hz : Phase d T z) (hd : 0 ≤ d) (h0 : z 0 = start)
    (ht : t ∈ Icc 0 T) : S (z t) + U (z t) ≤ 50.0001 := by
  apply (charge_limit (hz t ht).1).trans
  rw [hz.carrier_const hd ht, h0, carrier_start]
  norm_num

/-- The imbalance cancels every elongation step, including the split at
10-ACP. The only remaining terms are turnover of ACP-loaded enzymes. -/
theorem split_deriv (hd : 0 ≤ d)
    (hz : HasDerivWithinAt z (field (system d) (z t)) I t) :
    HasDerivWithinAt (fun a => S (z a) - U (z a) / ratio)
      (-Bs (z t) - Ds (z t) + (Bu (z t) + Du (z t)) / ratio) I t := by
  have h := (system_regular hd).deriv_total hz (chargeWeight 0 (-1) (1 / ratio) 0)
  rw [system, upstream_split _ _ (by intro i hi; cases i <;> first | exact hi.elim | rfl),
    downstream_charges] at h
  convert h.fun_neg using 1
  · funext a
    rw [total_charge]
    ring
  · ring

theorem coa_deriv (hd : 0 ≤ d)
    (hz : HasDerivWithinAt z (field (system d) (z t)) I t) :
    HasDerivWithinAt (fun a => coaB (z a) + coaC (z a)) (coaNet d (z t)) I t := by
  have h := (system_regular hd).deriv_total hz (chargeWeight 0 0 0 1)
  rw [system, upstream_zero _ _ (by intro i hi; cases i <;> first | exact hi.elim | rfl),
    downstream_charges] at h
  simpa [total_charge] using h

/-- All five bound CoA complexes vanish before the event. -/
structure NoCoA (x : X) : Prop where
  b4 : x (b 4) = 0
  b5 : x (b 5) = 0
  c4 : x (c 4) = 0
  c5 : x (c 5) = 0
  c6 : x (c 6) = 0

theorem Phase.noCoA (hz : Phase 0 T z) (h0 : z 0 = start)
    (ht : t ∈ Icc 0 T) : NoCoA (z t) := by
  have he := decreasing (q := fun a => coaNet 0 (z a))
    (fun a ha => coa_deriv le_rfl (hz a ha).2)
    (fun a ha => coaNet_nonpos (hz a ha).1) t ht
  simp [h0, start, coaB, coaC] at he
  have hp (i : Species) : 0 ≤ z t i := (hz t ht).1 i
  constructor <;> linarith only [he, hp (b 4), hp (b 5), hp (c 4), hp (c 5), hp (c 6)]

theorem NoCoA.b_total {x : X} (h : NoCoA x) (d g : ℝ) :
    (view d x g).b = boundBs x + boundBu x := by
  simp [boundBs, boundBu, view, Fin.sum_univ_succ, h.b4, h.b5]
  ring

theorem NoCoA.c_total {x : X} (h : NoCoA x) (d g : ℝ) :
    (view d x g).c = boundDs x + boundDu x := by
  simp [boundDs, boundDu, view, Fin.sum_univ_succ, h.c4, h.c5, h.c6]
  ring

theorem NoCoA.B {x : X} (h : NoCoA x) (d g : ℝ) :
    (view d x g).B = Bs x + Bu x := by
  rw [State.B, h.b_total, mul_add]
  rfl

theorem NoCoA.C {x : X} (h : NoCoA x) (d g : ℝ) :
    (view d x g).C = Ds x + Du x := by
  rw [← sum_outC]
  simp only [outC, ← Finset.sum_mul, ← Finset.mul_sum]
  change transferRate x * (∑ i, x (c i)) = _
  change transferRate x * (view d x g).c = _
  rw [h.c_total, mul_add]
  rfl

end Bridge
