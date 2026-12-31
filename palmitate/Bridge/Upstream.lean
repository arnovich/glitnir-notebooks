module

public import Bridge.Columns

/-!
# Fatty acid synthesis in the palmitate model

These are the 14 reaction columns for ACC_FabD, FabH and FabB in
Figshare 27302661 v1. The fixed acetyl-CoA concentration is its initial
particle count divided by the number of particles per µmol in 1 L.
The constants use the active parameter set. Both channels branching
at 10-ACP have that same substrate, including the one named 10uFabB.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Species

def upstreamSpecies : Species → Prop
  | acp | mal | a4 | a6 | a8 | a10 | a12 | a14 | a16 | a18
  | u10 | u12 | u14 | u16 | u18 | u20 => True
  | _ => False

def ratio : ℝ := 2.500870818826594

/-- Weighting the two branches by their relative throughput. -/
def split : X
  | a12 | a14 | a16 | a18 => -1
  | u12 | u14 | u16 | u18 | u20 => 1 / ratio
  | _ => 0

def acetyl : ℝ := 36132844559999998000 / 60221407599999999
def accKi : ℝ := 4.9770300000000001
def accExponent : ℝ := 1.0046200000000001

/-- The assigned long-chain pool includes free ACP derivatives only. -/
def longchain (x : X) := x a16 + x u16 + x u18 + x a18 + x u20

/-- Two-substrate rate with the common denominator of both kinetic laws. -/
def bi (v a b ka kb : ℝ) :=
  v * a * b / (ka * kb + a * kb + b * ka + a * b)

def acc (x : X) :=
  bi 100 acetyl (x acp) 500 10 * (accKi / (accKi + longchain x)) ^ accExponent

def initiation (x : X) :=
  bi (x fabH * 5) acetyl (x mal) 10 2

def elongation (i : Species) (s : ℝ) (x : X) :=
  bi (10 * x fabB * s) (x i) (x mal) 2.5 2.5

def elongate (i j : Species) (s : ℝ) : System :=
  step [i, mal] [j, acp] (elongation i s)

/-- Fixed species can enter the rates, but have no coordinate of their own.
The two 12-ACP branches reuse the 12 and 14 Vmax factors. -/
def upstream : System := fun w x =>
  step [acp] [mal] acc w x +
  step [mal] [a4] initiation w x +
  elongate a4 a6 0.33 w x +
  elongate a6 a8 0.86 w x +
  elongate a8 a10 0.97 w x +
  elongate a10 a12 0.97 w x +
  elongate a12 a14 1 w x +
  elongate a14 a16 0.3 w x +
  elongate a16 a18 0.02 w x +
  elongate a10 u12 (0.97 * ratio) w x +
  elongate u12 u14 1 w x +
  elongate u14 u16 0.3 w x +
  elongate u16 u18 0.15 w x +
  elongate u18 u20 0.01 w x

theorem bi_nonneg {v a b ka kb : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hka : 0 < ka) (hkb : 0 < kb) : 0 ≤ bi v a b ka kb := by
  unfold bi
  positivity

theorem bi_smooth {v a b : X → ℝ} {x : X} {ka kb : ℝ}
    (hv : ContDiffAt ℝ 1 v x) (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x)
    (pa : 0 ≤ a x) (pb : 0 ≤ b x) (hka : 0 < ka) (hkb : 0 < kb) :
    ContDiffAt ℝ 1 (fun y => bi (v y) (a y) (b y) ka kb) x := by
  have hd : 0 < ka * kb + a x * kb + b x * ka + a x * b x := by positivity
  exact ((hv.mul ha).mul hb).div
    (((contDiffAt_const.add (ha.mul contDiffAt_const)).add (hb.mul contDiffAt_const)).add
      (ha.mul hb)) hd.ne'

theorem longchain_nonneg (x : X) (hx : 0 ≤ x) : 0 ≤ longchain x :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (hx a16) (hx u16)) (hx u18)) (hx a18)) (hx u20)

theorem longchain_smooth (x : X) : ContDiffAt ℝ 1 longchain x := by
  unfold longchain
  fun_prop

theorem acc_rate : Rate [acp] acc := by
  have ha : 0 < acetyl := by norm_num [acetyl]
  have hk : 0 < accKi := by norm_num [accKi]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hd := add_pos_of_pos_of_nonneg hk (longchain_nonneg x hx)
    have hc : ContDiffAt ℝ 1 (fun y => accKi / (accKi + longchain y)) x :=
      contDiffAt_const.div (contDiffAt_const.add (longchain_smooth x)) hd.ne'
    unfold acc
    refine ContDiffAt.mul ?_ (hc.rpow_const_of_ne (div_pos hk hd).ne')
    exact bi_smooth contDiffAt_const contDiffAt_const (contDiffAt_apply ℝ _ acp x)
      ha.le (hx acp) (by norm_num) (by norm_num)
  · intro x hx
    have hd := add_pos_of_pos_of_nonneg hk (longchain_nonneg x hx)
    exact mul_nonneg (bi_nonneg (by norm_num) ha.le (hx acp) (by norm_num) (by norm_num))
      (Real.rpow_nonneg (div_pos hk hd).le _)
  · intro x _ i hi hz
    obtain rfl : i = acp := List.mem_singleton.mp hi
    simp [acc, bi, hz]

theorem initiation_rate : Rate [mal] initiation := by
  have ha : 0 < acetyl := by norm_num [acetyl]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact bi_smooth ((contDiffAt_apply ℝ _ fabH x).mul contDiffAt_const)
      contDiffAt_const (contDiffAt_apply ℝ _ mal x) ha.le (hx mal) (by norm_num) (by norm_num)
  · intro x hx
    exact bi_nonneg (mul_nonneg (hx fabH) (by norm_num)) ha.le (hx mal) (by norm_num) (by norm_num)
  · intro x _ i hi hz
    obtain rfl : i = mal := List.mem_singleton.mp hi
    simp [initiation, bi, hz]

theorem elongation_rate (i : Species) {s : ℝ} (hs : 0 ≤ s) : Rate [i, mal] (elongation i s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact bi_smooth ((contDiffAt_const.mul (contDiffAt_apply ℝ _ fabB x)).mul contDiffAt_const)
      (contDiffAt_apply ℝ _ i x) (contDiffAt_apply ℝ _ mal x)
      (hx i) (hx mal) (by norm_num) (by norm_num)
  · intro x hx
    exact bi_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hx fabB)) hs)
      (hx i) (hx mal) (by norm_num) (by norm_num)
  · intro x _ j hj hz
    simp at hj
    rcases hj with rfl | rfl <;> simp [elongation, bi, hz]

theorem elongate_regular (i j : Species) {s : ℝ} (hs : 0 ≤ s) : Regular (elongate i j s) :=
  (elongation_rate i hs).transfer [j, acp] le_rfl

theorem upstream_regular : Regular upstream := by
  unfold upstream
  repeat' apply Regular.add
  · exact acc_rate.transfer [mal] le_rfl
  · exact initiation_rate.transfer [a4] le_rfl
  all_goals exact elongate_regular _ _ (by norm_num [ratio])

/-- The upstream vector field does not depend on weights outside the ACP pool. -/
theorem upstream_congr {w v : X} (x : X) (h : ∀ i, upstreamSpecies i → w i = v i) :
    upstream w x = upstream v x := by
  simp only [upstream, elongate, step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h mal trivial, h acp trivial, h a4 trivial, h a6 trivial, h a8 trivial, h a10 trivial,
    h a12 trivial, h a14 trivial, h a16 trivial, h a18 trivial, h u12 trivial,
    h u14 trivial, h u16 trivial, h u18 trivial, h u20 trivial]

theorem upstream_zero (w x : X) (h : ∀ i, upstreamSpecies i → w i = 0) : upstream w x = 0 := by
  rw [upstream_congr (v := fun _ => 0) x h]
  simp [upstream, elongate, step]

theorem upstream_carrier (w x : X) (h : ∀ i, upstreamSpecies i → w i = 1) :
    upstream w x = 0 := by
  rw [upstream_congr (v := fun _ => 1) x h]
  simp [upstream, elongate, step]

/-- At the shared 10-ACP substrate the rate ratio is fixed even away
from steady state. Multiplication avoids a division by a possible zero rate. -/
theorem branch_rates (x : X) :
    elongation a10 (0.97 * ratio) x = ratio * elongation a10 0.97 x := by
  unfold elongation bi
  ring

theorem upstream_split (w x : X) (h : ∀ i, upstreamSpecies i → w i = split i) :
    upstream w x = 0 := by
  have hr : ratio ≠ 0 := by norm_num [ratio]
  rw [upstream_congr (v := split) x h]
  simp [upstream, elongate, step, split, branch_rates]
  field_simp
  ring

end Bridge
