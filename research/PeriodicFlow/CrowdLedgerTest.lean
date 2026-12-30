import PeriodicFlow.CrowdLedger

open PeriodicFlow Filter

-- Compare the two cumulative quantities directly from the three stage scales.
example (B : ℝ) :
    (∀ n : ℕ, (∑ j ∈ Finset.range n,
      let R := (2:ℝ)^j
      R^2 * (1/R) * (1/R^2)) ≤ 2) ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      let R := (2:ℝ)^j
      max 0 (R^3 - B * R^2 * Real.log (1 + R^2)) * (1/R) * (1/R^2)) atTop atTop :=
  crowd_ledger B

example (j : ℕ) : crowdLedgerExcess 0 j = 1 := by
  rw [(crowd_ledger_step 0 j).2]
  norm_num

example (B : ℝ) : ∀ᶠ j in atTop, 1/2 < crowdLedgerExcess B j :=
  (crowd_ledger_limit B).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))

#print axioms crowd_ledger_step
#print axioms crowd_ledger_limit
#print axioms crowd_ledger
