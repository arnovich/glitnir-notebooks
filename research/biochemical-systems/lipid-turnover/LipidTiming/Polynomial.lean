import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LipidTiming.Kernel

/-! # Polynomial timing profiles

A normalized power density and its reflection favor opposite ends of a gap.
Weighting one by `D` and the other by one keeps their two mixtures positive
even at the endpoints. Increasing the degree brings the ratio of their
first moments arbitrarily close to the pointwise bound.
-/

namespace LipidTiming
noncomputable section

open Filter Set Topology

theorem reach_pos {D : ℝ} {n : ℕ} (hd : 1 < D) (hn : 0 < n) :
    1 < reach D n := by
  have hd' := zero_lt_one.trans hd
  rw [reach, lt_div_iff₀ (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hd) (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]

theorem reach_lt {D : ℝ} {n : ℕ} (hd : 1 < D) : reach D n < D := by
  have hd' := zero_lt_one.trans hd
  rw [reach, div_lt_iff₀ (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hd) (show 0 < D + 1 by positivity)]

theorem tendsto_reach {D : ℝ} (hd : 1 < D) : Tendsto (reach D) atTop (𝓝 D) := by
  refine tendsto_order.mpr ⟨fun h hh => ?_, fun h hh =>
    Eventually.of_forall (fun _ => (reach_lt hd).trans hh)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((h - 1) * (D + 1) / (D - h))
  refine eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
  have hd' := zero_lt_one.trans hd
  have lt := (div_lt_iff₀ (sub_pos.mpr hh)).mp (hn.trans_le (Nat.cast_le.mpr hm))
  rw [reach, lt_div_iff₀ (by positivity)]
  linarith only [lt]

/-- Every strict target below the density bound is exceeded at finite degree. -/
theorem reach_limit {D h : ℝ} (hd : 1 < D) (hh : h < D) :
    ∃ n : ℕ, 0 < n ∧ h < reach D n :=
  ((eventually_gt_atTop (0 : ℕ)).and ((tendsto_order.mp (tendsto_reach hd)).1 h hh)).exists

private def late (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 1) * t ^ n
private def lateMass (n : ℕ) (t : ℝ) : ℝ := t ^ (n + 1)
private def lateMoment (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) / ((n : ℝ) + 2) * t ^ (n + 2)

private def early (n : ℕ) (t : ℝ) : ℝ := late n (1 - t)
private def earlyMass (n : ℕ) (t : ℝ) : ℝ := 1 - lateMass n (1 - t)
private def earlyMoment (n : ℕ) (t : ℝ) : ℝ :=
  earlyMass n t + (lateMoment n (1 - t) - lateMoment n 1)

private theorem lateMass_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (lateMass n) (late n t) t := by
  simpa [late] using! hasDerivAt_pow (n + 1) t

private theorem lateMoment_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (lateMoment n) (t * late n t) t := by
  have eq : t * late n t = ((n : ℝ) + 1) / ((n : ℝ) + 2) *
      (((n + 2 : ℕ) : ℝ) * t ^ (n + 2 - 1)) := by
    simp only [late, Nat.cast_add, Nat.cast_ofNat, Nat.succ_sub_one, pow_succ]
    field_simp
  rw [eq]
  exact (hasDerivAt_pow (n + 2) t).const_mul _

private theorem earlyMass_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (earlyMass n) (early n t) t := by
  have h := ((lateMass_deriv n (1 - t)).comp t ((hasDerivAt_id' t).const_sub 1)).const_sub 1
  simpa only [mul_neg_one, neg_neg] using! h

private theorem earlyMoment_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (earlyMoment n) (t * early n t) t := by
  have h := (lateMoment_deriv n (1 - t)).comp t ((hasDerivAt_id' t).const_sub 1)
  rw [show t * early n t = early n t + ((1 - t) * late n (1 - t)) * (-1) by
    unfold early
    ring]
  exact (earlyMass_deriv n t).add (h.sub_const (lateMoment n 1))

private def blend (D x y : ℝ) : ℝ := (D * x + y) / (D + 1)

private theorem blend_deriv {u v : ℝ → ℝ} {a b t : ℝ} (D : ℝ)
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun t => blend D (u t) (v t)) (blend D a b) t :=
  ((hu.const_mul D).add hv).div_const _

private theorem mul_blend (D t a b : ℝ) :
    t * blend D a b = blend D (t * a) (t * b) := by
  unfold blend
  ring

private theorem blend_pos {D a b : ℝ} (hd : 1 < D) (ha : 0 ≤ a) (hs : 0 < a + b) :
    0 < blend D a b := by
  apply div_pos _ (show 0 < D + 1 by linarith)
  linarith only [mul_le_mul_of_nonneg_right hd.le ha, hs]

private theorem blend_bound {D a b : ℝ} (hd : 1 < D) (hb : 0 ≤ b) :
    blend D a b ≤ D * blend D b a := by
  unfold blend
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (show 0 < D + 1 by linarith)]
  linarith only [mul_nonneg (show 0 ≤ D ^ 2 - 1 by nlinarith) hb]

private theorem density_bounds {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ early n t ∧ 0 ≤ late n t ∧ 0 < early n t + late n t := by
  have ha : 0 ≤ early n t := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have hb : 0 ≤ late n t := mul_nonneg (by positivity) (pow_nonneg ht.1 _)
  refine ⟨ha, hb, ?_⟩
  rcases ht.1.eq_or_lt with h | h
  · apply add_pos_of_pos_of_nonneg _ hb
    rw [← h]
    unfold early late
    simp
    positivity
  · exact add_pos_of_nonneg_of_pos ha (mul_pos (by positivity) (pow_pos h _))

/-- The density pair is the weighted mean of two reflected power laws.
Its cumulative and first-moment functions use the same weights. -/
def polyKernel {D : ℝ} (hd : 1 < D) (n : ℕ) (hn : 0 < n) :
    Kernel D (reach D n) where
  f t := blend D (early n t) (late n t)
  g t := blend D (late n t) (early n t)
  F t := blend D (earlyMass n t) (lateMass n t)
  G t := blend D (lateMass n t) (earlyMass n t)
  P t := blend D (earlyMoment n t) (lateMoment n t)
  Q t := blend D (lateMoment n t) (earlyMoment n t)
  first t := blend_deriv D (earlyMass_deriv n t) (lateMass_deriv n t)
  second t := blend_deriv D (lateMass_deriv n t) (earlyMass_deriv n t)
  momentPE t := by
    rw [mul_blend]
    exact blend_deriv D (earlyMoment_deriv n t) (lateMoment_deriv n t)
  momentPG t := by
    rw [mul_blend]
    exact blend_deriv D (lateMoment_deriv n t) (earlyMoment_deriv n t)
  start := by
    simp [earlyMoment, earlyMass, lateMoment, lateMass, blend]
  stop := by
    have hd' := zero_lt_one.trans hd
    have den : D + 1 ≠ 0 := by positivity
    have h : reach D n + 1 ≠ 0 := by linarith [reach_pos hd hn]
    simp [earlyMoment, earlyMass, lateMoment, lateMass, blend, div_self den, -one_div]
    constructor <;> apply (eq_div_iff h).mpr
    all_goals
      unfold reach
      field_simp
      ring
  pos t ht := by
    obtain ⟨ha, hb, hs⟩ := density_bounds (n := n) ht
    exact ⟨blend_pos hd ha hs, blend_pos hd hb (by rwa [add_comm])⟩
  compare t ht := by
    obtain ⟨ha, hb, _⟩ := density_bounds (n := n) ht
    exact ⟨blend_bound hd hb, blend_bound hd ha⟩
  smooth := by
    have hl : Continuous (late n) := continuous_const.mul (continuous_id.pow n)
    have he : Continuous (early n) := hl.comp (continuous_const.sub continuous_id)
    exact ⟨((continuous_const.mul he).add hl).div_const _,
      ((continuous_const.mul hl).add he).div_const _⟩

end
end LipidTiming
