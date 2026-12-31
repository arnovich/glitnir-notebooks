module

public import Budget.Ledger

/-! A positive linear functional that cannot increase between additions.
The estimate applies throughout the orthant, including truncated states. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Turnover Species Set

/-- Add the conserved carrier and enzyme totals to the chain inventory.
PL has weight fourteen. The free donor has weight seven. -/
def weights : X :=
  costWeight 1 7 + (14:ℝ) • group pl + chargeWeight 1 1 1 0 +
    (coord freeB + group b) + (coord freeC + group c) + coord fabH + coord fabB

def mass : Y →L[ℝ] ℝ := read 7 weights

theorem positive_weights (i : Species) : 1 ≤ weights i := by
  cases i
  case b j => fin_cases j <;> norm_num [weights, costWeight, group, coord, chargeWeight]
  case c j => fin_cases j <;> norm_num [weights, costWeight, group, coord, chargeWeight]
  all_goals norm_num [weights, costWeight, group, coord, chargeWeight]

theorem component_bound {v : Y} (hv : 0 ≤ v) (i : Option Species) : v i ≤ mass v := by
  have hn (j : Species) : 0 ≤ weights j * speciesPart v j :=
    mul_nonneg (zero_le_one.trans (positive_weights _)) (hv (some j))
  rw [mass,read_apply]
  cases i with
  | none =>
    have h : 0 ≤ total weights (speciesPart v) := Finset.sum_nonneg fun j _ => hn j
    have hu : 0 ≤ v none := hv _
    linarith only [hu,h]
  | some i =>
    have hu : 0 ≤ v none := hv _
    apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) hu)
    apply le_trans _ (Finset.single_le_sum (f := fun j => weights j * speciesPart v j)
      (fun j _ => hn j) (Finset.mem_univ i))
    exact le_mul_of_one_le_left (hv (some i)) (positive_weights i)

theorem feed_mass (q : ℝ) : mass (feed q) = 7*q := by
  rw [mass,read_apply]
  change 7*q + total weights 0 = _
  simp [total]

theorem fabB_free (d : ℝ) (x : X) : system d (coord fabB) x = 0 := by
  rw [no_upstream]
  · simp [coord]
  · intro i
    cases i <;> simp [upstreamSpecies,coord]

theorem carrier_free (d : ℝ) (x : X) : system d (chargeWeight 1 1 1 0) x = 0 := by
  rw [system, upstream_carrier _ _ (by intro i hi; cases i <;> first | exact hi.elim | rfl),
    downstream_charges]
  ring

theorem balance_rate {D : ℝ} (hd : 0 ≤ D) {x : X} (hx : 0 ≤ x) :
    system_variant 0 D weights x - 7 * net16 D x ≤ 0 := by
  have hp := (variant_regular (gamma := 0) le_rfl hd).project
  rw [← hp weights]
  rw [weights,total_add,total_add,total_add,total_add,total_add,total_add,total_scale]
  simp only [hp]
  rw [variant_unchanged _ _ (group pl) _ (by simp [group,coord]),
    variant_unchanged _ _ (chargeWeight 1 1 1 0) _ rfl,
    variant_unchanged _ _ (coord freeB + group b) _ (by simp [group,coord]),
    variant_unchanged _ _ (coord freeC + group c) _ (by simp [group,coord]),
    variant_unchanged _ _ (coord fabH) _ (by simp [coord]),
    variant_unchanged _ _ (coord fabB) _ (by simp [coord]),
    drift_W _ 0,carrier_free,conserve_B,conserve_C,fabH_fixed,fabB_free]
  have hw : 0 ≤ (view D x 0).removal :=
    mul_nonneg (by norm_num [growth]) (stock_nonneg hx)
  have he : (view D x 0).J = gross x := rfl
  linarith only [cost_rate D hx,hw,he]

theorem mass_rate {v : Y} (hv : 0 ≤ v) : mass (rhs 0 v) ≤ 0 := by
  rw [mass,read_rhs _ _ _ hv]
  exact balance_rate (hv none) (fun i => hv (some i))

end Budget
