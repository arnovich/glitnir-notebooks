module

public import Bridge.Pairs
public import Bridge.LPA

/-! A signed count distinguishing saturated and unsaturated chains.
The branching ratio cancels the 10-ACP split. Individual PL conversion
terms remain visible even as the distribution over PA changes. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

def rho : ℝ := 1 / ratio

def pairTag (s u : ℝ) : X
  | pa i => pairWeight s u i
  | _ => 0

theorem total_tag (s u : ℝ) (x : X) :
    total (pairTag s u) x =
      (s+s) * Pk .ss x + (s+u) * Pk .mixed x + (u+u) * Pk .uu x := by
  have he : pairTag s u = ∑ i, pairWeight s u i • coord (pa i) := by
    funext j
    cases j <;> simp [Finset.sum_apply, coord, pairTag]
  unfold Pk
  rw [he, ← part_linear (fun i => x (pa i)) s u]
  simp only [total, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  exact congrArg (pairWeight s u i * ·) (total_coord (pa i) x)

theorem weighted_rows (s u : ℝ) (x : X) :
    (∑ i, ∑ j, rowWeight s u j * outC x i j) = s * Cs x + u * Cu x := by
  rw [Finset.sum_comm]
  simp only [outC, ← Finset.mul_sum]
  simp only [← mul_assoc, ← Finset.sum_mul]
  change ((∑ j, rowWeight s u j * conversion x j) * ∑ i, x (c i)) = _
  rw [show (∑ j, rowWeight s u j * conversion x j) =
    s * (conversion x 0 + conversion x 2) + u * (conversion x 1 + conversion x 3) by
      simp [Fin.sum_univ_succ, rowWeight]; ring]
  unfold Cs Cu
  ring

theorem weighted_columns (s u : ℝ) {x : X} (hn : NoCoA x) :
    (∑ i, ∑ j, colWeight s u (siteC i).chain * outC x i j) = s * Ds x + u * Du x := by
  have hh (i : Fin 7) : ∑ j, colWeight s u (siteC i).chain * outC x i j =
      colWeight s u (siteC i).chain * (transferRate x * x (c i)) := by
    simp only [outC, ← Finset.mul_sum, ← Finset.sum_mul, transferRate]
  simp only [hh]
  simp [Fin.sum_univ_succ, siteC, colWeight, hn.c4, hn.c5, hn.c6,
    Ds, Du, boundDs, boundDu]
  ring

theorem drift_tag (s u : ℝ) {x : X} (hn : NoCoA x) :
    system 0 (pairTag s u) x =
      s * Cs x + u * Cu x + (s * Ds x + u * Du x) -
        ((s+s) * Jk .ss x + (s+u) * Jk .mixed x + (u+u) * Jk .uu x) := by
  rw [no_upstream]
  · simp only [pairTag, pair_rowCol, sub_self, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero, sub_zero, zero_sub, neg_mul, Finset.sum_neg_distrib, add_mul,
      Finset.sum_add_distrib, weighted_rows, weighted_columns s u hn]
    rw [← sub_eq_add_neg, part_linear]
    simp only [Jk, add_mul]
  · intro i
    cases i <;> simp [upstreamSpecies, pairTag]

def imbalance (x : X) :=
  S x - U x / ratio + Ls x - rho * Lu x + total (pairTag 1 (-rho)) x

def imbalanceRate (x : X) :=
  -(2 * Jk .ss x + (1-rho) * Jk .mixed x - 2 * rho * Jk .uu x)

theorem imbalance_deriv {z : ℝ → X} {I : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (hn : NoCoA (z t)) :
    HasDerivWithinAt (fun a => imbalance (z a)) (imbalanceRate (z t)) I t := by
  have h := (system_regular (d := 0) le_rfl).deriv_total hz (pairTag 1 (-rho))
  rw [drift_tag _ _ hn] at h
  have he := (hn.C 0 0).symm.trans (partition_C 0 0 (z t))
  apply ((((split_deriv le_rfl hz).add (Ls_deriv hz hn)).sub
    ((Lu_deriv hz hn).const_mul rho)).add h).congr_deriv
  unfold imbalanceRate
  rw [show (Bu (z t) + Du (z t)) / ratio = rho * (Bu (z t) + Du (z t)) by
    unfold rho; ring]
  linarith only [congrArg (rho * ·) he]

end Bridge
