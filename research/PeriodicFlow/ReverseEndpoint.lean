import PeriodicFlow.FarFinite
import PeriodicFlow.ReverseSplit

/-! Any fixed shortfall relative to dissipation, up to quadratic error,
is enough. Failure forces the opposite inequality for every such shortfall. -/
namespace PeriodicFlow
open Filter

variable {Z : Spectrum} {T δ : ℝ} {z g : ℕ → ℝ → Spectrum}

private theorem reverse_absorb {δ p I U V g b c : ℝ} (hc : 0 < c) (hb : b^2 ≤ c*p)
    (pay : δ*(2-δ)*p ≤ δ*I + 2*δ*(U-V) + g*b) :
    δ^4*p ≤ 2*δ^3*(I + 2*(U-V-(1-δ)*p)) + c*g^2 := by
  have p1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ δ^4 by positivity)
  have p2 := mul_le_mul_of_nonneg_left pay (show 0 ≤ c*δ^2 by positivity)
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [p1,p2,sq_nonneg (c*g-δ^2*b)]

theorem reverse_upper {n : ℕ} {u f : ℝ → Spectrum} {h : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : 0 ≤ T)
    (hh : 0 ≤ h) (hd : 0 < δ) :
    δ^4 * farDrain (2^n) u T ≤
      2*δ^3*(mass (velocity frequency Z)^2 + 2*(forwardWork (2^n) u h T -
        backwardWork (2^n) u h T - (1-δ)*farDrain (2^n) u T)) + farPrice Z * h^4 := by
  have bal := far_balance_scaled cut data ht hh hd
  rw [reverse_split cut ht h] at bal
  have pay : δ*(2-δ)*farDrain (2^n) u T ≤ δ*mass (velocity frequency Z)^2 +
      2*δ*(forwardWork (2^n) u h T - backwardWork (2^n) u h T) +
      4*h^2*mass Z^2 * logBudget u T := by
    linarith only [bal,mul_le_mul_of_nonneg_left (transit_initial cut data) hd.le,
      mul_nonneg hd.le (visc_rate_nonneg (2^n) u T)]
  have pos : 0 < farScale Z := by unfold farScale; positivity
  refine (reverse_absorb pos (far_product cut data ht) pay).trans_eq ?_
  unfold farPrice
  ring

variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem reverse_obstruction (fail : ¬ LogRegular Z T) (hd : 0 < δ) (H K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h^2 ≤ H * n →
      backwardWork (2^n) (z n) h T + (1-δ)*farDrain (2^n) (z n) T + K*(n:ℝ)^2 <
        forwardWork (2^n) (z n) h T := by
  let I := mass (velocity frequency Z)^2
  let L := 2*δ^3*(I+2*K) + farPrice Z * H^2
  have hi : 0 ≤ 2*δ^3*I := by unfold I; positivity
  have hp : 0 ≤ farPrice Z := by unfold farPrice farScale; positivity
  filter_upwards [far_drain_obstruction cuts data ht fail (L / δ^4),
    eventually_ge_atTop (1:ℕ)] with n large big
  intro h hh gap
  have one : (1:ℝ) ≤ n := by exact_mod_cast big
  have cost := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg h) gap 2) hp
  have start := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) one) hi
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at large
  unfold L at large
  unfold I at start large
  apply (mul_lt_mul_iff_right₀ (show 0 < 4*δ^3 by positivity)).mp
  linarith only [start,cost,large,reverse_upper (cuts n) data ht.le hh hd]

theorem reverse_endpoint (hd : 0 < δ) (h : ℕ → ℝ) (H K : ℝ)
    (gap : ∀ᶠ n : ℕ in atTop, 0 ≤ h n ∧ (h n)^2 ≤ H * n)
    (small : ∃ᶠ n : ℕ in atTop, forwardWork (2^n) (z n) (h n) T ≤
      backwardWork (2^n) (z n) (h n) T + (1-δ)*farDrain (2^n) (z n) T + K*(n:ℝ)^2) :
    LogRegular Z T ∧ ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 ≤ r →
      farWork (2^n) (z n) r T ≤ B := by
  have reg : LogRegular Z T := by
    by_contra fail
    obtain ⟨n,low,⟨pos,cap⟩,high⟩ :=
      (small.and_eventually (gap.and (reverse_obstruction cuts data ht fail hd H K))).exists
    exact (high (h n) pos cap).not_ge low
  exact ⟨reg,far_uniform cuts data ht reg⟩

end PeriodicFlow
