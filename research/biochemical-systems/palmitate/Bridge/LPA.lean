module

public import Bridge.Charges

/-!
# LPA partitions and unsaturated occupancy

Each PlsC turnover consumes an LPA and contributes a second acyl chain.
Here Cs and Cu refer to the first chain. Ds and Du count the second.
The saturation bounds use only the total concentration in each LPA pair.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

/-- Unsaturated binding intensities for each enzyme, excluding CoA. -/
def unsatB (x : X) := 50 * x u16 + 1000 * x u18
def unsatC (x : X) := kon * x u16 + kon * x u18 + kon * x u20

theorem unsat_order {x : X} (hx : 0 ≤ x) : unsatB x ≤ unsatC x := by
  have hp (i : Species) : 0 ≤ x i := hx i
  unfold unsatB unsatC kon
  linarith only [hp u16, hp u18, hp u20]

variable {z : ℝ → X} {I : Set ℝ} {t : ℝ}

def boundBuRate (x : X) := unsatB x * x freeB - 100 * boundBu x - Bu x

theorem boundBu_deriv
    (hz : HasDerivWithinAt z (field (system 0) (z t)) I t) :
    HasDerivWithinAt (fun a => boundBu (z a))
      (boundBuRate (z t)) I t := by
  have h := (system_regular (d := 0) le_rfl).deriv_total hz (coord (b 1) + coord (b 3))
  simp only [total_add, total_coord] at h
  apply h.congr_deriv
  rw [no_upstream]
  · simp [coord]
    simp [Fin.sum_univ_succ, inB, outB, association, siteB, Origin.level, Bu, boundBu, unsatB, boundBuRate]
    ring
  · intro i
    cases i <;> simp [upstreamSpecies, coord]

/-- Classifying LPA by chain gives a second partition of PlsC turnover. -/
def Ls (x : X) := x (lpa 0) + x (lpa 2)
def Lu (x : X) := x (lpa 1) + x (lpa 3)
def Cs (x : X) := (conversion x 0 + conversion x 2) * (∑ i, x (c i))
def Cu (x : X) := (conversion x 1 + conversion x 3) * (∑ i, x (c i))

theorem partition_L (d g : ℝ) (x : X) :
    (view d x g).L = Ls x + Lu x := by
  simp [State.L, view, Ls, Lu, Fin.sum_univ_succ]
  ring

theorem partition_C (d g : ℝ) (x : X) :
    (view d x g).C = Cs x + Cu x := by
  rw [← sum_outC]
  simp only [outC, ← Finset.sum_mul, ← Finset.mul_sum]
  simp [Cs, Cu, Fin.sum_univ_succ]
  ring

theorem Ls_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (hn : NoCoA (z t)) :
    HasDerivWithinAt (fun a => Ls (z a)) (Bs (z t) - Cs (z t)) I t := by
  have h := (system_regular (d := 0) le_rfl).deriv_total hz (coord (lpa 0) + coord (lpa 2))
  simp only [total_add, total_coord] at h
  apply h.congr_deriv
  rw [no_upstream]
  · simp [coord]
    simp [Fin.sum_univ_succ, outB, outC, siteB, Bs, boundBs, Cs, hn.b4]
    ring
  · intro i
    cases i <;> simp [upstreamSpecies, coord]

theorem Lu_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (hn : NoCoA (z t)) :
    HasDerivWithinAt (fun a => Lu (z a)) (Bu (z t) - Cu (z t)) I t := by
  have h := (system_regular (d := 0) le_rfl).deriv_total hz (group lpa)
  rw [drift_L 0 0, hn.B, partition_C] at h
  have he (a : ℝ) : total (group lpa) (z a) = Ls (z a) + Lu (z a) :=
    (total_group lpa (z a)).trans (partition_L 0 0 (z a))
  have hdif := h.fun_sub (Ls_deriv hz hn)
  simp only [he, add_sub_cancel_left] at hdif
  exact hdif.congr_deriv (by ring)

variable {x : X} {h : ℝ}

theorem Ls_nonneg (hx : 0 ≤ x) : 0 ≤ Ls x := add_nonneg (hx _) (hx _)
theorem Lu_nonneg (hx : 0 ≤ x) : 0 ≤ Lu x := add_nonneg (hx _) (hx _)

theorem conversion_lower (hx : 0 ≤ x) (i j : Fin 4)
    (hh : 0 ≤ h) (hle : h ≤ x (lpa i) + x (lpa j)) :
    kC * (h / (km + h)) ≤ conversion x i + conversion x j := by
  have hm : 0 < km := by norm_num [km]
  have hk : 0 ≤ kC := by norm_num [kC]
  have hn : 0 ≤ x (lpa i) + x (lpa j) := add_nonneg (hx _) (hx _)
  have he := sum_saturation ![x (lpa i), x (lpa j)]
    (by intro a; fin_cases a <;> exact hx _) hm hk
  simp [Fin.sum_univ_succ] at he
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hk) he
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hm hh) (add_pos_of_pos_of_nonneg hm hn)]
  linarith only [mul_le_mul_of_nonneg_right hle hm.le]

theorem conversion_upper (hx : 0 ≤ x) (i : Fin 4) : conversion x i ≤ kC :=
  mul_le_of_le_one_right (by norm_num [kC])
    ((div_le_one (add_pos_of_pos_of_nonneg (by norm_num [km]) (hx (lpa i)))).mpr
      (le_add_of_nonneg_left (by norm_num [km])))

theorem Cs_lower (hx : 0 ≤ x) (d g : ℝ) (hh : 0 ≤ h) (hle : h ≤ Ls x) :
    kC * (h / (km + h)) * (view d x g).c ≤ Cs x :=
  mul_le_mul_of_nonneg_right (conversion_lower hx 0 2 hh hle)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => hx (c i))

theorem Cu_lower (hx : 0 ≤ x) (d g : ℝ) (hh : 0 ≤ h) (hle : h ≤ Lu x) :
    kC * (h / (km + h)) * (view d x g).c ≤ Cu x :=
  mul_le_mul_of_nonneg_right (conversion_lower hx 1 3 hh hle)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => hx (c i))

theorem Cs_nonneg (hx : 0 ≤ x) : 0 ≤ Cs x := by
  simpa using Cs_lower hx 0 0 le_rfl (Ls_nonneg hx)

theorem Cu_nonneg (hx : 0 ≤ x) : 0 ≤ Cu x := by
  simpa using Cu_lower hx 0 0 le_rfl (Lu_nonneg hx)

theorem Cs_upper (hx : 0 ≤ x) (d g : ℝ) : Cs x ≤ 2 * kC * (view d x g).c := by
  rw [two_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (conversion_upper hx 0) (conversion_upper hx 2))
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => hx (c i))

theorem Cu_upper (hx : 0 ≤ x) (d g : ℝ) : Cu x ≤ 2 * kC * (view d x g).c := by
  rw [two_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (conversion_upper hx 1) (conversion_upper hx 3))
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => hx (c i))

/-- If unsaturated PlsB occupancy is high relative to PlsC, the remaining
free PlsB is small enough to bound its influx by PlsC influx. -/
theorem boundBu_compare (hx : 0 ≤ x) (he : Totals x) (g : ℝ)
    (hb : 1.13 * (view 0 x g).c ≤ boundBu x) :
    boundBuRate x - 1.13 * ((view 0 x g).netC - (view 0 x g).C) ≤
      -100 * (boundBu x - 1.13 * (view 0 x g).c) - Bu x + 1.13 * (Cs x + Cu x) := by
  have hp (i : Species) : 0 ≤ x i := hx i
  have hs : boundBu x ≤ ∑ i, x (b i) := by
    simp [boundBu, Fin.sum_univ_succ]
    linarith only [hp (b 0), hp (b 2), hp (b 4), hp (b 5)]
  have et : eB ≤ 1.13 * eC := by norm_num [eB, eC]
  have hf : x freeB ≤ 1.13 * x freeC := by
    change 1.13 * (∑ i, x (c i)) ≤ _ at hb
    linarith only [he.B, he.C, hs, hb, et]
  have hu : unsatB x ≤ onC x := by
    apply (unsat_order hx).trans
    unfold onC unsatC kon
    linarith only [hp a16]
  have hn : 0 ≤ onC x := by
    unfold onC kon
    linarith only [hp a16, hp u16, hp u18, hp u20]
  have hc : eC - (view 0 x g).c = x freeC := by
    change eC - (∑ i, x (c i)) = _
    linarith only [he.C]
  rw [partition_C, State.netC, hc, boundBuRate]
  have ha : (view 0 x g).assocC = onC x := by simp [State.assocC, view]
  rw [ha]
  linarith only [mul_le_mul hu hf (hp freeB) hn]

end Bridge
