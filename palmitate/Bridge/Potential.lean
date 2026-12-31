module

public import Bridge.Floor

/-!
# Accounting for precursor storage before the event

A chain of length n holds n/2 − 1 malonyl units. Count the same
amount while it is bound to PlsB or PlsC. Thus binding and release
cancel, while each elongation moves exactly one unit out of malonyl-ACP.
This estimate uses no computed trajectory.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

/-- Weight 0.198 per acyl chain and 0.038 per malonyl unit.
No acyl-CoA complexes are occupied before the event. -/
def chainWeight : X
  | mal => 0.038
  | a4 => 0.236
  | a6 => 0.274
  | a8 => 0.312
  | a10 | u10 => 0.35
  | a12 | u12 => 0.388
  | a14 | u14 => 0.426
  | a16 | u16 => 0.464
  | a18 | u18 => 0.502
  | u20 => 0.54
  | b i => ![0.464, 0.464, 0.502, 0.502, 0, 0] i
  | c i => ![0.464, 0.464, 0.502, 0.54, 0, 0, 0] i
  | _ => 0

/-- p = 0 and p = 1 are the two smooth parts of the lag correction. -/
def E (p : ℝ) (x : X) :=
  total chainWeight x - 0.13 * branch x + 0.003 * 0.628 * (warm x).b +
    0.005 * 0.408 * (warm x).c - 0.021 * p * lag x

def ERate (p : ℝ) (x : X) :=
  system 0 chainWeight x - 0.13 * branchRate x +
    0.003 * 0.628 * ((warm x).netB - (warm x).B) +
    0.005 * 0.408 * ((warm x).netC - (warm x).C) - 0.021 * p * lagRate x

variable {x : X} {p T t : ℝ} {z : ℝ → X} {I : Set ℝ}

theorem E_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (h : Feasible (z t)) (p : ℝ) :
    HasDerivWithinAt (fun s => E p (z s)) (ERate p (z t)) I t := by
  have hh := (system_regular (d := 0) le_rfl).deriv_total hz
  have hb := hh (group b)
  have hc := hh (group c)
  simp only [total_group, drift_b 0 0 h.totals] at hb
  simp only [total_group, drift_c 0 0 h.totals] at hc
  have hl : HasDerivWithinAt (fun a => lag (z a)) (lagRate (z t)) I t :=
    (boundBu_deriv hz).sub (hc.const_mul 1.13)
  exact ((((hh chainWeight).sub ((split_deriv le_rfl hz).const_mul 0.13)).add
    (hb.const_mul (0.003 * 0.628))).add (hc.const_mul (0.005 * 0.408))).sub
    (hl.const_mul (0.021 * p))

theorem E_start (p : ℝ) : E p start = 0 := by
  have h : total chainWeight start = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases i <;> simp [chainWeight, start]
  simp [E, h, branch, S, U, lag, warm, view, start, boundBs, boundBu, boundDs, boundDu]

/-- Every chain counted in S or U receives at least 0.198, and no
carrier receives more than 0.54. -/
theorem chain_bounds (hx : 0 ≤ x) :
    0.198 * (S x + U x) ≤ total chainWeight x ∧
    total chainWeight x ≤ 0.54 * carrier x := by
  have w (i : Species) :
      chargeWeight 0 0.198 0.198 0 i ≤ chainWeight i ∧
      chainWeight i ≤ chargeWeight 0.54 0.54 0.54 0 i := by
    cases i
    case b i => fin_cases i <;> norm_num [chargeWeight, chainWeight]
    case c i => fin_cases i <;> norm_num [chargeWeight, chainWeight]
    all_goals norm_num [chargeWeight, chainWeight]
  have lo : total (chargeWeight 0 0.198 0.198 0) x ≤ total chainWeight x :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (w i).1 (hx i)
  have hi : total chainWeight x ≤ total (chargeWeight 0.54 0.54 0.54 0) x :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (w i).2 (hx i)
  rw [total_charge] at lo hi
  unfold carrier
  constructor <;> linarith only [lo, hi]

theorem Feasible.E_bounds (h : Feasible x) (hc : carrier x ≤ 50.0001)
    (hp : (p = 0 ∧ lag x ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag x)) :
    0 ≤ E p x ∧ E p x ≤ 30 := by
  have hn (i : Species) : 0 ≤ x i := h.pos i
  have hs : 0 ≤ S x := by
    unfold S boundBs boundDs
    linarith only [hn a12, hn a14, hn a16, hn a18, hn (b 0), hn (b 2), hn (c 0)]
  have hu : 0 ≤ boundBu x := add_nonneg (hn _) (hn _)
  have hl : boundBu x ≤ U x := by
    unfold U boundDu
    linarith only [hn u12, hn u14, hn u16, hn u18, hn u20, hn (c 1), hn (c 2), hn (c 3)]
  have hb := h.physical.b_le
  have hd := h.physical.c_le
  unfold eB at hb
  unfold eC at hd
  have he : branch x ≤ S x :=
    sub_le_self _ (div_nonneg (hu.trans hl) (by norm_num [ratio]))
  have hlag : lag x ≤ boundBu x := sub_le_self _ (mul_nonneg (by norm_num) h.physical.c)
  obtain ⟨lo, hi⟩ := chain_bounds h.pos
  rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  all_goals
    unfold E
    constructor
    · linarith only [hs, hu, hl, lo, he, hlag, h.physical.b, h.physical.c]
    · linarith only [hc, hi, h.branch_bounds.1, hb, hd, hp]

theorem Phase.E_bounds (hz : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T)
    (hp : (p = 0 ∧ lag (z t) ≤ 0) ∨ (p = 1 ∧ 0 ≤ lag (z t))) :
    0 ≤ E p (z t) ∧ E p (z t) ≤ 30 := by
  refine (hz.feasible h0 ht).E_bounds ?_ hp
  rw [hz.carrier_const le_rfl ht, h0, carrier_start]
  norm_num

/-- Exact cancellation of all twelve elongations. -/
theorem upstream_chain (x : X) :
    upstream chainWeight x = 0.198 * initiation x + 0.038 * acc x := by
  simp [upstream, elongate, step, chainWeight]
  ring

/-- Charging the maximal possible length 18 to each saturated chain
and length 20 to each unsaturated chain only increases the apparent
loss. The difference is a sum of nonnegative shorter-chain terms. -/
theorem downstream_chain (hx : 0 ≤ x) :
    -(0.502 * (Bs x + Ds x) + 0.54 * (Bu x + Du x)) ≤ downstream 0 chainWeight x := by
  have hb (i : Fin 6) : bind (siteB i) freeB (b i) 0 chainWeight x = 0 := by
    fin_cases i <;> simp [bind_value, siteB, Origin.substrates, chainWeight]
  have hc (i : Fin 7) : bind (siteC i) freeC (c i) 0 chainWeight x = 0 := by
    fin_cases i <;> simp [bind_value, siteC, Origin.substrates, chainWeight]
  have ht (i : Fin 7) : ∑ j, transferC i j chainWeight x =
      -(chainWeight (c i)) * (transferRate x * x (c i)) := by
    fin_cases i <;> simp [transferC, step, siteC, Origin.returns, chainWeight, transferRate,
      Finset.sum_mul, Finset.mul_sum]
  have hm (i : Fin 16) : makePL i chainWeight x = 0 := by simp [makePL, step, chainWeight]
  have hd (i : Fin 16) : dilute i chainWeight x = 0 := by simp [dilute, step, chainWeight]
  rw [← sub_nonneg]
  have he : downstream 0 chainWeight x - -(0.502 * (Bs x + Ds x) + 0.54 * (Bu x + Du x)) =
      0.038 * (feedback x * (x (b 0) + 2 * x (b 1) + x (b 3)) +
        transferRate x * (x (c 0) + 2 * x (c 1) + x (c 2))) := by
    simp only [downstream, hb, hc, ht, hm, hd, Finset.sum_const_zero, zero_add, add_zero]
    simp [Fin.sum_univ_succ, transferB, step, siteB, Origin.returns, chainWeight,
      Bs, Ds, Bu, Du, boundBs, boundDs, boundBu, boundDu]
    ring
  rw [he]
  have hn (i : Species) : 0 ≤ x i := hx i
  have hB := feedback_nonnegative hx
  have hC := transferRate_nonneg hx
  exact mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg hB (by linarith only [hn (b 0), hn (b 1), hn (b 3)]))
    (mul_nonneg hC (by linarith only [hn (c 0), hn (c 1), hn (c 2)])))

/-- The two branches share 10-ACP. Their exact kinetic ratio yields
the asymmetric coefficients on the PlsB turnover terms. -/
theorem Feasible.supply_reduction (h : Feasible x) (p : ℝ) :
    0.198 * initiation x + 0.038 * acc x + floorH x p ≤
      (warm x).B + (warm x).C + ERate p x := by
  have hp (i : Species) : 0 ≤ x i := h.pos i
  have hu : 0 ≤ Bu x := mul_nonneg (feedback_nonnegative h.pos) (add_nonneg (hp _) (hp _))
  have hd : 0 ≤ Ds x := mul_nonneg (transferRate_nonneg h.pos) (hp _)
  have hv : 0 ≤ Du x := mul_nonneg (transferRate_nonneg h.pos)
    (add_nonneg (add_nonneg (hp _) (hp _)) (hp _))
  have hb : (warm x).B = Bs x + Bu x := h.absent.B 0 0
  have hc : (warm x).C = Ds x + Du x := h.absent.C 0 0
  unfold ERate floorH branchRate ratio
  rw [system, upstream_chain]
  ring_nf
  linarith only [downstream_chain h.pos, hb, hc, hu, hd, hv]

end Bridge
