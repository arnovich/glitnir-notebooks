import PeriodicFlow.TransferRatioNotebook

open PeriodicFlow.Notebooks PeriodicFlow

example {T : ℝ} {Z : Spectrum} (data : PhysicalData Z) (ht : 0 < T) :
    ∃ u f : ℕ → ℝ → Spectrum, (∀ n, LogCut (2^n) T Z (u n) (f n)) ∧
      (LogRegular Z T ↔ ∃ᶠ n in Filter.atTop, transferFraction u T n ≤ 1/2) :=
  ratio_test_exists data ht

example {T : ℝ} {Z : Spectrum} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    {c : ℝ} (pos : 0 < c) (low : c < 1) :
    ¬ Filter.Tendsto (transferFraction u T) Filter.atTop (nhds c) :=
  ratio_no_middle cuts data ht pos low

#print axioms ratio_test_exists
#print axioms ratio_no_middle
