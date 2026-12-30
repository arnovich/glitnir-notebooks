import PeriodicFlow.SecondSlab

/-! A logarithmic lower bound on a fixed progression loses only an
additive constant on passage to the whole monotone sequence. -/
namespace PeriodicFlow
open Filter

private theorem peak_stride {S : ℕ → ℝ} (mono : Monotone S) {P : ℕ} (hp : 0 < P)
    {b C : ℝ} (hb : 0 ≤ b) (growth : ∀ᶠ m : ℕ in atTop,
      b * Real.log ((m:ℝ)+1) ≤ C + 17 * S (P*m+1)) :
    ∀ᶠ n : ℕ in atTop, b * Real.log ((n:ℝ)+2) ≤
      C + b * Real.log ((P:ℝ)+2) + 17 * S n := by
  obtain ⟨k, tail⟩ := eventually_atTop.mp growth
  filter_upwards [eventually_ge_atTop (P*k+1)] with n hn
  let m := (n-1)/P
  have large : k ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; omega)
  have low : P*m+1 ≤ n := by
    have h : P*m ≤ n-1 := Nat.mul_div_le _ _
    omega
  have high : n+2 ≤ (P+2)*(m+1) := by
    have h : n-1 < (m+1)*P := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self m)
    rw [Nat.mul_comm, Nat.mul_add] at h
    rw [Nat.add_mul, Nat.mul_add]
    omega
  have logs := Real.log_le_log (by positivity : 0 < (n:ℝ)+2)
    (by exact_mod_cast high : (n:ℝ)+2 ≤ (P+2:ℝ)*(m+1:ℝ))
  rw [Real.log_mul (by positivity) (by positivity)] at logs
  linarith only [mul_le_mul_of_nonneg_left logs hb, tail m large, mono low]

/-- Arbitrarily large logarithmic slopes along possibly different progressions
imply eventual domination of every fixed logarithmic slope. -/
theorem peak_limit {S : ℕ → ℝ} (mono : Monotone S)
    (growth : ∀ D : ℕ, 6 ≤ D → ∃ P : ℕ, 0 < P ∧ ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
      (D:ℝ)/8 * Real.log ((m:ℝ)+1) ≤ C + 17 * S (P*m+1)) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * Real.log ((n:ℝ)+2) < S n := by
  obtain ⟨D, big⟩ := exists_nat_gt (max 6 (136*A))
  obtain ⟨six, slope⟩ := max_lt_iff.mp big
  have hd : 6 ≤ D := by exact_mod_cast six.le
  have gap : 0 < (D:ℝ)/8 - 17*A := by linarith only [slope]
  obtain ⟨P, hp, C, cost⟩ := growth D hd
  have lim : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (2:ℝ)
      tendsto_natCast_atTop_atTop)
  have wide := lim.eventually_gt_atTop ((C + (D:ℝ)/8 * Real.log ((P:ℝ)+2)) /
    ((D:ℝ)/8 - 17*A))
  filter_upwards [peak_stride mono hp (by positivity) cost, wide] with n hn large
  linarith only [hn, (div_lt_iff₀ gap).mp large]

end PeriodicFlow
