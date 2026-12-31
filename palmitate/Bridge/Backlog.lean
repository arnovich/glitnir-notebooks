module

public import Bridge.Labels

/-!
Four linear observables bound the amount of LPA waiting for PlsC.
Two count the imbalance in the saturated branch. Two track unsaturated
LPA directly. Each pair allows for a delay in enzyme occupancy.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

def warm (x : X) := view 0 x 0

def lag (x : X) := boundBu x - 1.13 * (warm x).c
def lagRate (x : X) := boundBuRate x - 1.13 * ((warm x).netC - (warm x).C)

def branch (x : X) := S x - U x / ratio
def branchRate (x : X) := -Bs x - Ds x + (Bu x + Du x) / ratio

def waiting (x : X) := Ls x + (rho + 0.07119) * Lu x + branch x
def waitingRate (x : X) := Bs x - Cs x + (rho + 0.07119) * (Bu x - Cu x) + branchRate x

def levelQ (x : X) : Fin 4 → ℝ :=
  ![waiting x, waiting x + 0.063 * lag x, 1.4 * Lu x, 1.4 * Lu x + 0.126 * lag x]

def rateQ (x : X) : Fin 4 → ℝ :=
  ![waitingRate x, waitingRate x + 0.063 * lagRate x,
    1.4 * (Bu x - Cu x), 1.4 * (Bu x - Cu x) + 0.126 * lagRate x]

def through (x : X) := Cs x + Bu x
def inventory (x : X) := stock x + (warm x).P + (warm x).L
def transferred (x : X) := stock x + (warm x).P + Lu x

/-- Conditions known at each point before the switch. -/
structure Feasible (x : X) : Prop where
  pos : 0 ≤ x
  totals : Totals x
  absent : NoCoA x
  limit : S x + U x ≤ 50.0001

variable {x : X} {d T : ℝ} {z : ℝ → X} {t : ℝ}

theorem Phase.feasible (hz : Phase 0 T z) (h0 : z 0 = start) (ht : t ∈ Icc 0 T) :
    Feasible (z t) :=
  ⟨(hz t ht).1, hz.totals le_rfl (h0.symm ▸ start_totals) t ht,
    hz.noCoA h0 ht, hz.branch_limit le_rfl h0 ht⟩

theorem Feasible.physical (h : Feasible x) : (warm x).Physical :=
  view_physical h.pos le_rfl h.totals _

theorem Feasible.branch_bounds (h : Feasible x) : -20 ≤ branch x ∧ branch x ≤ 50.0001 := by
  have hp (i : Species) : 0 ≤ x i := h.pos i
  have hs : 0 ≤ S x := by
    unfold S boundBs boundDs
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (hp _) (hp _)) (hp _)) (hp _)) (add_nonneg (hp _) (hp _))) (hp _)
  have hu : 0 ≤ U x := by
    unfold U boundBu boundDu
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (hp _) (hp _)) (hp _)) (hp _)) (hp _)) (add_nonneg (hp _) (hp _)))
        (add_nonneg (add_nonneg (hp _) (hp _)) (hp _))
  unfold branch ratio
  ring_nf
  constructor <;> linarith only [hs, hu, h.limit]

theorem Feasible.lag_upper (h : Feasible x) : lag x ≤ 0.451 := by
  have he := h.physical.b_le
  change (view 0 x 0).b ≤ eB at he
  rw [h.absent.b_total] at he
  have hs : 0 ≤ boundBs x := add_nonneg (h.pos _) (h.pos _)
  unfold eB at he
  unfold lag
  linarith only [hs, he, h.physical.c]

theorem Feasible.lag_rate (h : Feasible x) (hi : 0 ≤ lag x) :
    lagRate x ≤ -100 * lag x - Bu x + 1.13 * (Cs x + Cu x) :=
  boundBu_compare h.pos h.totals 0 (sub_nonneg.mp hi)

theorem Feasible.waiting_rate (h : Feasible x) :
    waitingRate x ≤ 0.87119 * Bu x - 0.6 * Cs x - 0.07119 * Cu x := by
  have he := (h.absent.C 0 0).symm.trans (partition_C 0 0 x)
  have hd : 0 ≤ Ds x := mul_nonneg (transferRate_nonneg h.pos) (h.pos _)
  have hb : 0 ≤ Bu x := mul_nonneg (feedback_nonnegative h.pos)
    (add_nonneg (h.pos _) (h.pos _))
  unfold waitingRate branchRate rho ratio
  ring_nf
  linarith only [he, hd, hb, Cs_nonneg h.pos, Cu_nonneg h.pos]

theorem total_transferred (x : X) : inventory x = transferred x + Ls x := by
  unfold inventory transferred warm
  rw [partition_L]
  ring

theorem levelQ_deriv {I : Set ℝ} (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (h : Feasible (z t)) (i : Fin 4) :
    HasDerivWithinAt (fun a => levelQ (z a) i) (rateQ (z t) i) I t := by
  have hc := (system_regular (d := 0) le_rfl).deriv_total hz (group c)
  simp only [total_group, drift_c 0 0 h.totals] at hc
  have hl : HasDerivWithinAt (fun a => lag (z a)) (lagRate (z t)) I t :=
    (boundBu_deriv hz).sub (hc.const_mul 1.13)
  have hu := Lu_deriv hz h.absent
  have hw : HasDerivWithinAt (fun a => waiting (z a)) (waitingRate (z t)) I t :=
    ((Ls_deriv hz h.absent).add (hu.const_mul (rho + 0.07119))).add (split_deriv le_rfl hz)
  fin_cases i
  · exact hw
  · exact hw.add (hl.const_mul 0.063)
  · exact hu.const_mul 1.4
  · exact (hu.const_mul 1.4).add (hl.const_mul 0.126)

theorem inventory_deriv {I : Set ℝ} (hz : HasDerivWithinAt z (field (system 0) (z t)) I t) :
    HasDerivWithinAt (fun a => inventory (z a))
      ((warm (z t)).B - (warm (z t)).removal) I t := by
  have hh := (system_regular (d := 0) le_rfl).deriv_total hz
  have h := ((hh (group pl)).add (hh (group pa))).add (hh (group lpa))
  simp only [total_group, drift_L 0 0, drift_P 0 0, drift_W 0 0] at h
  exact h.congr_deriv (by unfold warm; ring)

theorem transferred_deriv {I : Set ℝ} (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (hn : NoCoA (z t)) : HasDerivWithinAt (fun a => transferred (z a))
      (through (z t) - (warm (z t)).removal) I t := by
  have h := (inventory_deriv hz).fun_sub (Ls_deriv hz hn)
  simp only [total_transferred, add_sub_cancel_right] at h
  exact h.congr_deriv (by unfold warm through; rw [hn.B]; ring)

end Bridge
