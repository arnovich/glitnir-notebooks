module

public import Bridge.Charges
public import Bridge.Trace

/-! PA grouped by the number of saturated chains. Each group is
converted by at least the rate obtained by concentrating that group in
a single species. The groups need not be at equilibrium. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species

def rowWeight (s u : ℝ) : Fin 4 → ℝ := ![s, u, s, u]
def colWeight (s u : ℝ) : Fin 4 → ℝ := ![s, u, u, u]

/-- Row and column refer to the first and second chains of a PA species. -/
def pairWeight (s u : ℝ) (i : Fin 16) :=
  rowWeight s u (finProdFinEquiv.symm i : Fin 4 × Fin 4).1 +
    colWeight s u (finProdFinEquiv.symm i : Fin 4 × Fin 4).2

theorem pair_rowCol (s u : ℝ) (i j : Fin 4) :
    pairWeight s u (rowCol i j) = rowWeight s u i + colWeight s u j := by
  simp [pairWeight, rowCol]

inductive Pair
  | ss | mixed | uu
  deriving DecidableEq

def kind (i : Fin 16) : Pair :=
  let ij : Fin 4 × Fin 4 := finProdFinEquiv.symm i
  if ij.1 = 0 ∨ ij.1 = 2 then
    if ij.2 = 0 then .ss else .mixed
  else if ij.2 = 0 then .mixed else .uu

def part (k : Pair) (f : Fin 16 → ℝ) := ∑ i, if kind i = k then f i else 0
def Pk (k : Pair) (x : X) := part k (fun i => x (pa i))
def Jk (k : Pair) (x : X) := part k (synthesis x)

theorem part_sum (f : Fin 16 → ℝ) :
    (∑ i, f i) = part .ss f + part .mixed f + part .uu f := by
  simp only [part, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : kind i <;> simp

theorem part_linear (f : Fin 16 → ℝ) (s u : ℝ) :
    ∑ i, pairWeight s u i * f i =
      (s+s) * part .ss f + (s+u) * part .mixed f + (u+u) * part .uu f := by
  simp only [part, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨⟨j,k⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 4)).surjective i
  simp only [kind, pairWeight, Equiv.symm_apply_apply]
  fin_cases j <;> fin_cases k <;> norm_num [rowWeight, colWeight, add_comm]

theorem P_sum (x : X) (d g : ℝ) :
    (view d x g).P = Pk .ss x + Pk .mixed x + Pk .uu x := part_sum _

theorem J_sum (x : X) (d g : ℝ) :
    (view d x g).J = Jk .ss x + Jk .mixed x + Jk .uu x := part_sum _

theorem Pk_pos (k : Pair) {x : X} (hx : 0 ≤ x) : 0 ≤ Pk k x := by
  unfold Pk part
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hx _
  · exact le_rfl

theorem Jk_min (k : Pair) {x : X} (hx : 0 ≤ x) :
    vmax * (Pk k x / (10 + Pk k x)) ≤ Jk k x := by
  let p : Fin 16 → ℝ := fun i => if kind i = k then x (pa i) else 0
  have hp (i : Fin 16) : 0 ≤ p i := by
    unfold p
    split
    · exact hx _
    · exact le_rfl
  refine (sum_saturation p hp (K := 10) (V := vmax) (by norm_num)
    (by norm_num [vmax])).trans_eq ?_
  unfold Jk part
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : kind i = k <;> simp [p, h, synthesis]

theorem Jk_pos (k : Pair) {x : X} (hx : 0 ≤ x) : 0 ≤ Jk k x :=
  (mul_nonneg (by norm_num [vmax]) (div_nonneg (Pk_pos k hx)
    (add_nonneg (by norm_num) (Pk_pos k hx)))).trans (Jk_min k hx)

end Bridge
