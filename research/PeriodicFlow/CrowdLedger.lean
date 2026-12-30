import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A scalar budget test. At radius R take source energy 1/R, R³ outputs
and duration 1/R². These choices specify no Fourier coefficients or flow.
They show why a bound on the cumulative viscous rate alone does not bound
the cumulative weighted number of outputs. -/
noncomputable section
namespace PeriodicFlow
open Real Filter

def crowdLedgerDissipation (j : ℕ) : ℝ :=
  let R := (2:ℝ)^j
  R^2 * (1/R) * (1/R^2)

def crowdLedgerExcess (B : ℝ) (j : ℕ) : ℝ :=
  let R := (2:ℝ)^j
  max 0 (R^3 - B * R^2 * log (1 + R^2)) * (1/R) * (1/R^2)

theorem crowd_ledger_step (B : ℝ) (j : ℕ) :
    let R := (2:ℝ)^j
    crowdLedgerDissipation j = (1/2:ℝ)^j ∧
      crowdLedgerExcess B j = max 0 (1 - B * (log (1 + R^2) / R)) := by
  intro R
  constructor
  · rw [crowdLedgerDissipation,div_pow,one_pow]
    field_simp
  have pos : 0 < R := by unfold R; positivity
  change max 0 (R^3 - B * R^2 * log (1 + R^2)) * (1/R) * (1/R^2) = _
  rw [max_mul_of_nonneg _ _ (by positivity),max_mul_of_nonneg _ _ (by positivity),
    zero_mul,zero_mul]
  congr 1
  field_simp

/-- Each stage eventually costs nearly one for any fixed allowance. -/
theorem crowd_ledger_limit (B : ℝ) : Tendsto (crowdLedgerExcess B) atTop (nhds 1) := by
  have scale := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hl : Tendsto (fun r : ℝ => log r / r) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have small : Tendsto (fun j : ℕ => log (1 + ((2:ℝ)^j)^2) / 2^j) atTop (nhds 0) := by
    have cap := ((tendsto_inv_atTop_zero.comp scale).const_mul (log 2)).add
      ((hl.comp scale).const_mul 2)
    simp only [mul_zero,add_zero,Function.comp_def] at cap
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cap ?_ ?_
    · exact fun j => div_nonneg (log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) (by positivity)
    intro j
    let R := (2:ℝ)^j
    have one : 1 ≤ R := one_le_pow₀ (by norm_num)
    have pos := zero_lt_one.trans_le one
    have le : 1 + R^2 ≤ 2 * R^2 := by linarith only [one_le_pow₀ (n := 2) one]
    have up := log_le_log (by positivity) le
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at up
    exact (div_le_div_of_nonneg_right up pos.le).trans_eq (by unfold R; ring)
  have result := (tendsto_const_nhds (x := (0:ℝ))).max ((small.const_mul B).const_sub 1)
  simp only [mul_zero,sub_zero,max_eq_right zero_le_one] at result
  exact result.congr' (Eventually.of_forall fun j => (crowd_ledger_step B j).2.symm)

/-- Uniformly bounded dissipation can coexist with divergent cumulative
excess at the scalar level. -/
theorem crowd_ledger (B : ℝ) :
    (∀ n : ℕ, (∑ j ∈ Finset.range n, crowdLedgerDissipation j) ≤ 2) ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, crowdLedgerExcess B j) atTop atTop := by
  constructor
  · intro n
    have geo := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp_rw [fun j => (crowd_ledger_step B j).1]
    exact (geo.summable.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)).trans_eq
      (geo.tsum_eq.trans (by norm_num))
  have nn (j : ℕ) : 0 ≤ crowdLedgerExcess B j := by
    rw [(crowd_ledger_step B j).2]
    exact le_max_left _ _
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg nn).mp
  intro summable
  exact one_ne_zero (tendsto_nhds_unique (crowd_ledger_limit B) summable.tendsto_atTop_zero)

end PeriodicFlow
