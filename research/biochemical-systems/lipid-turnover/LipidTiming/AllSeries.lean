import LipidTiming.History
import LipidTiming.Positive

/-! # Exact agreement with all 760 positive-time signals

The same responses work across all six series. Every retention
is specified in advance. The source and timing may vary by
series and by gap. Existence says nothing about plausibility of
the required rates, coverages or response factors. -/

namespace LipidTiming

open Filter

theorem all_six {a b : Fin 10 → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {r₁ r₂ r₃ r₄ r₅ r₆ : ℕ → ℝ}
    (h₁ : Prescribed 5 r₁) (h₂ : Prescribed 5 r₂)
    (h₃ : Prescribed 6 r₃) (h₄ : Prescribed 4 r₄)
    (h₅ : Prescribed 6 r₅) (h₆ : Prescribed 6 r₆) :
    ∃ D : ℝ, 1 < D ∧ History 5 1 D D a b palmA r₁ ∧ History 5 1 D D a b palmB r₂ ∧
      History 6 1 D D a b oleA r₃ ∧ History 4 1 D D a b oleB r₄ ∧
      History 6 1 D D a b cisA r₅ ∧ History 6 1 D D a b cisB r₆ := by
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_gt_atTop (1 : ℝ), exact_history ha hb palmA_pos h₁,
    exact_history ha hb palmB_pos h₂, exact_history ha hb oleA_pos h₃,
    exact_history ha hb oleB_pos h₄, exact_history ha hb cisA_pos h₅,
    exact_history ha hb cisB_pos h₆] with D hd s t u v w x
  exact ⟨hd,s,t,u,v,w,x⟩

end LipidTiming
