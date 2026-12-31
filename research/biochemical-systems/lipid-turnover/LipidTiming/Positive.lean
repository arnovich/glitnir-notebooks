import LipidTiming.Rows

/-! # All ten signals are positive in both classes on every retained row -/

namespace LipidTiming

private theorem from_naturals (n : ℕ) (table : ℕ → Integers)
    (test : ∀ t : Fin (n+1), ∀ i, 0 < (table t.val).pe i ∧ 0 < (table t.val).pg i) :
    ∀ t ≤ n, Positive (table t).read := by
  intro t ht i
  have P := test ⟨t, Nat.lt_succ_iff.mpr ht⟩ i
  exact ⟨Nat.cast_pos.mpr P.1, Nat.cast_pos.mpr P.2⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem palmA_pos : ∀ t ≤ 5, Positive (palmA t) :=
  from_naturals 5 palmAInts (by decide +kernel)

theorem palmB_pos : ∀ t ≤ 5, Positive (palmB t) :=
  from_naturals 5 palmBInts (by decide +kernel)

theorem oleA_pos : ∀ t ≤ 6, Positive (oleA t) :=
  from_naturals 6 oleAInts (by decide +kernel)

theorem oleB_pos : ∀ t ≤ 4, Positive (oleB t) :=
  from_naturals 4 oleBInts (by decide +kernel)

theorem cisA_pos : ∀ t ≤ 6, Positive (cisA t) :=
  from_naturals 6 cisAInts (by decide +kernel)

theorem cisB_pos : ∀ t ≤ 6, Positive (cisB t) :=
  from_naturals 6 cisBInts (by decide +kernel)

end LipidTiming
