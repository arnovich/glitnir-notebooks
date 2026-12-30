import PeriodicFlow.TransferFraction

open PeriodicFlow Filter
variable {T : ℝ} {Z : Spectrum} {u f : ℕ → ℝ → Spectrum}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

example (reg : LogRegular Z T) :
    Tendsto (transferFraction u T) atTop (nhds 0) :=
  transfer_fraction_regular cuts data ht reg

example (fail : ¬ LogRegular Z T) :
    ∀ᶠ n in atTop, (99:ℝ)/100 < transferFraction u T n :=
  transfer_fraction_obstruction cuts data ht fail (by norm_num)

example : LogRegular Z T ↔ ∃ᶠ n in atTop, transferFraction u T n ≤ 1/2 :=
  transfer_fraction_iff cuts data ht (by norm_num) (by norm_num)

example (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    LogRegular Z T ↔ ∃ᶠ n in atTop, transferFraction u T n ≤ r :=
  transfer_fraction_iff cuts data ht hr hr'
