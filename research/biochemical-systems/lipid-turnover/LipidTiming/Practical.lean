import LipidTiming.OneLimit
import LipidTiming.Rates
import LipidTiming.Replication

/-! # Practical comparisons

For each series allow a separate calibration. The common check
removes the weakest PG channel. The rate comparison on the first
series allows arbitrary variation of the source. -/

namespace LipidTiming

variable {ι : Type*} [Fintype ι] {n : ℕ} {m : ℕ → Row ι} {r : ℕ → ℝ}

theorem excludes_both (h : ¬ Bounded n (factor 0.01) 1.09 m) :
    ¬ Fits n (factor 0.01) 1.5 1.5 m r := by
  intro f
  apply h
  exact (f.necessary (by norm_num) (by norm_num)).weaken (by norm_num [factor])
    le_rfl (by norm_num [trade])

namespace Replication

def Mismatch (n : ℕ) (rows : ℕ → Row (Fin 10)) : Prop :=
  ∀ r, ¬ Fits n (factor 0.01) 1.5 1.5 (pullback dropOne rows) r ∧
       ¬ Fits n (factor 0.01) 1.5 1.5 rows r

theorem Checked.mismatch {rows : ℕ → Row (Fin 10)} (h : Checked n rows) : Mismatch n rows :=
  fun _ => ⟨excludes_both h.nine_one, excludes_both h.ten_one⟩

theorem six :
    Mismatch 5 palmA ∧ Mismatch 5 palmB ∧ Mismatch 6 oleA ∧ Mismatch 4 oleB ∧
    Mismatch 6 cisA ∧ Mismatch 6 cisB :=
  ⟨palmitateA.mismatch, palmitateB.mismatch, palmitoleateA.mismatch,
    palmitoleateB.mismatch, cisA_check.mismatch, cisB_check.mismatch⟩

end Replication

namespace Palm

theorem rate_test :
    ¬ Possible 5 (factor 0.02) palmA r (fun {s} {_ _} g => 1/2 ≤ s ∧
      ∀ t ∈ unit, g.pe.rate t ≤ 1.2 * g.pg.rate t ∧ g.pg.rate t ≤ 1.2 * g.pe.rate t) := by
  intro fit
  have B : Bounded 5 (factor 0.02) 1.30 palmA :=
    fit.bound fun g h => g.timing (g.skew_of_rates_half h.1 h.2)
  exact Limits.palm_two (B.weaken (by norm_num [factor]) le_rfl (by norm_num))

theorem equal_rates :
    ¬ Possible 5 (factor 0.03) palmA r (fun g => ∀ t ∈ unit, g.pe.rate t = g.pg.rate t) := by
  intro fit
  have B : Bounded 5 (factor 0.03) 1 palmA :=
    fit.bound fun g h => g.timing (g.skew_of_equal_rates h)
  have h := bounds.1.trans (necessary (by norm_num [factor]) le_rfl zero_le_one B)
  norm_num [factor] at h

end Palm
end LipidTiming
