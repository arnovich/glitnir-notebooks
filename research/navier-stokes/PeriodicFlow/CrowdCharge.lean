import PeriodicFlow.CrowdBudget
import PeriodicFlow.CrowdLog
import PeriodicFlow.CrowdRate
import PeriodicFlow.CrowdStock

/-! A selection covers the transfer if the remaining signed work is
within a specified fraction of palinstrophy. The selection can vary
arbitrarily with the state. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t δ B G : ℝ}

def CrowdCovers (δ N : ℝ) (u : ℝ → Spectrum) (t : ℝ) (A : Fan) : Prop :=
  (∀ k q, A k q → frequency q ≤ frequency k) ∧
  residenceTransfer N u t ≤ fanAbs N A (velocity frequency (u t)) +
    (1 - 3*δ/4) * residenceViscosity N u t

theorem crowd_all_positive (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) :
    CrowdCovers 1 (2^n) u t (crowdPositive (velocity frequency (u t))) :=
  ⟨fun _ _ h => h.1.le, (crowd_upper cut data ht).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (rise_viscosity_nonneg _ _ _)))⟩

/-- Scale both work and palinstrophy in the scalar estimate. -/
theorem crowd_residual_reserve (rule : CrowdReserveRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hd : 0 < δ)
    {A : Fan} (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    {R : ℝ} (cover : residenceTransfer (2^n) u t ≤ fanAbs (2^n) A (velocity frequency (u t)) +
      (1 - 3*δ/4) * residenceViscosity (2^n) u t + R) :
    δ * (crowdSlope δ (2^n) u t - 2*R) + δ^2/4 * residenceViscosity (2^n) u t ≤
      4 * viscRate (2^n) u t * crowdLoad (2^n) A (velocity frequency (u t)) := by
  let V := velocity frequency (u t)
  let F := residenceTransfer (2^n) u t
  let W := fanAbs (2^n) A V
  let P := residenceViscosity (2^n) u t
  let Y := viscRate (2^n) u t
  let H := crowdLoad (2^n) A V
  have hp : 0 ≤ P := rise_viscosity_nonneg _ _ _
  have bound : W^2 ≤ 4 * P * Y * H := crowd_rate cut data ht A ord
  have left : F - R ≤ W + (1 - 3*δ/4)*P := sub_le_iff_le_add.mpr cover
  have pay := rule (δ*(F-R-P)+δ^2*P) (δ*W) Y (δ^2*P) H (visc_rate_nonneg _ _ _)
    (by positivity) (crowd_load_nonneg _ _ _)
    (by linarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg δ)])
    (by linarith only [mul_le_mul_of_nonneg_left left hd.le])
  change δ*(2*(F-P)+δ/4*P-2*R)+δ^2/4*P ≤ 4*Y*H
  linarith only [pay]

theorem crowd_reserve (rule : CrowdReserveRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hd : 0 < δ)
    {A : Fan} (cover : CrowdCovers δ (2^n) u t A) :
    δ * crowdSlope δ (2^n) u t + δ^2/4 * residenceViscosity (2^n) u t ≤
      4 * viscRate (2^n) u t * crowdLoad (2^n) A (velocity frequency (u t)) := by
  simpa using crowd_residual_reserve rule cut data ht hd cover.1 (R := 0)
    (by simpa using cover.2)

theorem crowd_charge (rule : CrowdReserveRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hd : 0 < δ)
    {A : Fan} (cover : CrowdCovers δ (2^n) u t A) :
    δ * crowdRatio δ (2^n) u t ≤ 4 * crowdLoad (2^n) A (velocity frequency (u t)) := by
  have low := crowd_stock_ge ((2:ℝ)^n) u ht.1 hd
  rw [crowdRatio,← mul_div_assoc]
  apply (div_le_iff₀ (zero_lt_one.trans_le (crowd_stock_one _ _ ht.1 hd))).mpr
  have less := mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left one_pos.le).trans low)
    (crowd_load_nonneg ((2:ℝ)^n) A (velocity frequency (u t)))
  linarith only [crowd_reserve rule cut data ht hd cover,less,
    mul_nonneg (sq_nonneg δ) (rise_viscosity_nonneg ((2:ℝ)^n) u t)]

private theorem crowd_product {P Y U H C L : ℝ}
    (hy : 0 ≤ Y) (hp : 0 ≤ P) (hu : 1+Y ≤ U) (hc : 0 ≤ C) (hg : 0 ≤ G)
    (slope : δ*L + δ^2/4*P ≤ 4*Y*H)
    (cost : 4*H ≤ δ^2 * (C * (1+Real.log (1+Y)) * Y + P/(4*(1+Y))) + 4*G) :
    δ * (L / U / (1 + Real.log U)) ≤ δ^2 * C * Y + 4*G := by
  have yu : Y ≤ U := (le_add_of_nonneg_left one_pos.le).trans hu
  have lu := Real.log_le_log (by positivity) hu
  have nn := Real.log_nonneg (show 1 ≤ 1+Y from le_add_of_nonneg_right hy)
  have ul := nn.trans lu
  have up : 0 < U := lt_of_lt_of_le (by positivity) hu
  have ylog : Y * (1 + Real.log (1+Y)) ≤ U * (1 + Real.log U) :=
    mul_le_mul yu (by linarith only [lu]) (by positivity) up.le
  have pay : Y * (P/(4*(1+Y))) ≤ P/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hp]
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.log U)).mpr
  apply (div_le_iff₀ up).mpr
  have g : Y ≤ U * (1 + Real.log U) := by
    linarith only [yu,mul_nonneg up.le ul]
  linarith only [slope,mul_le_mul_of_nonneg_left cost hy,
    mul_le_mul_of_nonneg_left pay (sq_nonneg δ),
    mul_le_mul_of_nonneg_left ylog (show 0 ≤ δ^2*C*Y by positivity),
    mul_le_mul_of_nonneg_left g hg]

/-- At the logarithmic scale, a growing output count can be charged
against the finite energy loss, leaving only its excess to be controlled. -/
theorem crowd_log_residual (rule : CrowdReserveRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hd : 0 < δ)
    {A : Fan} (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    {R : ℝ} (cover : residenceTransfer (2^n) u t ≤ fanAbs (2^n) A (velocity frequency (u t)) +
      (1 - 3*δ/4) * residenceViscosity (2^n) u t + R) (hb : 0 ≤ B) (hg : 0 ≤ G)
    (load : crowdLoad (2^n) A (velocity frequency (u t)) ≤
      δ^2 * B * crowdLog (2^n) u t + G) :
    δ * crowdSecond δ (2^n) u t ≤ δ^2 * crowdFactor B * viscRate (2^n) u t + 4*G +
      2 * δ * R / crowdStock δ (2^n) u t / (1 + Real.log (crowdStock δ (2^n) u t)) := by
  have est := crowd_log_bound ((2:ℝ)^n) u t hb
  dsimp only at est
  have pay := crowd_product (visc_rate_nonneg _ _ _) (rise_viscosity_nonneg _ _ _)
    (crowd_stock_ge _ _ ht.1 hd) (crowd_factor_nonneg hb) hg
    (crowd_residual_reserve rule cut data ht hd ord cover)
    (by linarith only [load,mul_le_mul_of_nonneg_left est (sq_nonneg δ)])
  unfold crowdSecond crowdRatio
  rw [← sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) pay
  simp only [div_eq_mul_inv]
  ring

theorem crowd_log_charge (rule : CrowdReserveRule) (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hd : 0 < δ)
    {A : Fan} (cover : CrowdCovers δ (2^n) u t A) (hb : 0 ≤ B) (hg : 0 ≤ G)
    (load : crowdLoad (2^n) A (velocity frequency (u t)) ≤
      δ^2 * B * crowdLog (2^n) u t + G) :
    δ * crowdSecond δ (2^n) u t ≤ δ^2 * crowdFactor B * viscRate (2^n) u t + 4*G := by
  simpa using crowd_log_residual rule cut data ht hd cover.1 (R := 0)
    (by simpa using cover.2) hb hg load

end PeriodicFlow
