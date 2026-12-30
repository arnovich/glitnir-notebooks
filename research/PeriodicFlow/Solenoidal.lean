import PeriodicFlow.Globalize
import PeriodicFlow.Characters
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Each normalized pressure projection annihilates the longitudinal component.
Consequently incompressibility and the zero spatial mean persist throughout a flow. -/

namespace PeriodicFlow
open Set
open scoped InnerProductSpace

/-- Modewise form of vanishing divergence. -/
def Solenoidal (u : RefGrid → RefSpace) : Prop :=
  ∀ k, ⟪refVector k, u k⟫_ℂ = 0

theorem transverse_leray (k : RefGrid) (hk : k ≠ 0) (z : RefSpace) :
    ⟪refVector k, leray (refDirection k) z⟫_ℂ = 0 := by
  have hn := ref_direction_unit k hk
  have hd : ⟪refDirection k, leray (refDirection k) z⟫_ℂ = 0 := by
    simp [leray, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  have hv : ‖refVector k‖ ≠ 0 := mt (ref_length_zero k).mp hk
  have e : ‖refVector k‖ • refDirection k = refVector k := by
    rw [refDirection, smul_smul, mul_inv_cancel₀ hv, one_smul]
  rw [← e, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, hd, mul_zero]

theorem transverse_pair (a b : RefGrid → RefSpace) (k p : RefGrid) :
    ⟪refVector k, weightedPair refDirection a b k p⟫_ℂ = 0 := by
  by_cases hk : k = 0
  · simp [weightedPair, hk]
  simp [weightedPair, hk, inner_smul_right, inner_add_right, transverse_leray k hk]

theorem transverse_flux (a : RefGrid → RefSpace) (ha : Summable fun k => ‖a k‖) :
    Solenoidal (flux refDirection a) := by
  intro k
  have hp := (convolution_bound refDirection a a ref_direction_unit ha ha).1 k
  rw [flux, bilinear, inner_smul_right, ← innerSL_apply_apply,
    ContinuousLinearMap.map_tsum _ hp]
  simp [innerSL_apply_apply, transverse_pair]

/-- A homogeneous heat mode with vanishing initial value stays zero. -/
theorem heat_zero_mode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (d : ℝ)
    (hc : ContinuousOn z (Icc 0 t)) (hz : z 0 = 0)
    (he : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt z (-(d • z s)) s) : z t = 0 := by
  let f := fun s => Real.exp (d * s) • z s
  have cf : ContinuousOn f (Icc 0 t) := by unfold f; fun_prop
  have hf (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) : HasDerivAt f (0:E) s := by
    have hexp : HasDerivAt (fun x => Real.exp (d * x)) (Real.exp (d * s) * d) s := by
      simpa using ((hasDerivAt_id' s).const_mul d).exp
    have h := hexp.smul (he s hs)
    rw [smul_neg, smul_smul, neg_add_cancel] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cf
    (f' := fun _ => (0:E)) hf (continuous_const.intervalIntegrable _ _)
  have fz : f t = 0 := by simpa [f, hz, eq_comm] using h
  exact (smul_eq_zero.mp fz).resolve_left (Real.exp_ne_zero _)

variable {x : RefGrid → RefSpace} {u : ℝ → RefGrid → RefSpace}

theorem transverse_flow (hu : GlobalFlow refDirection (fun k => ‖refVector k‖) x u)
    (hx : Solenoidal x) (t : ℝ) (ht : 0 ≤ t) : Solenoidal (u t) := by
  intro k
  have seg := hu.2.1 t ht
  apply heat_zero_mode (z := fun s => ⟪refVector k, u s k⟫_ℂ) ht (‖refVector k‖^2)
    (continuousOn_const.inner (seg.smooth.base.cont k)) (by rw [hu.1]; exact hx k)
  intro s hs
  have h := HasDerivAt.inner ℂ (hasDerivAt_const s (refVector k)) (seg.eqn k s hs)
  have ha := seg.smooth.velocities.base.series s (Ioo_subset_Icc_self hs)
  have hv := transverse_flux _ ha k
  rw [inner_zero_left, add_zero, inner_sub_right, hv, zero_sub,
    ← innerSL_apply_apply, ContinuousLinearMap.map_smul_of_tower, innerSL_apply_apply] at h
  exact h

theorem transverse_velocity (hu : GlobalFlow refDirection (fun k => ‖refVector k‖) x u)
    (hx : Solenoidal x) (t : ℝ) (ht : 0 ≤ t) :
    Solenoidal (velocity (fun k => ‖refVector k‖) (u t)) := by
  intro k
  rw [velocity, ← innerSL_apply_apply, ContinuousLinearMap.map_smul_of_tower,
    innerSL_apply_apply, transverse_flow hu hx t ht k, smul_zero]

theorem mean_flow (hu : GlobalFlow refDirection (fun k => ‖refVector k‖) x u)
    (hx : x 0 = 0) (t : ℝ) (ht : 0 ≤ t) : u t 0 = 0 := by
  have seg := hu.2.1 t ht
  apply heat_zero_mode (z := fun s => u s 0) ht (‖refVector 0‖ ^ 2)
    (seg.smooth.base.cont 0) (by rw [hu.1, hx])
  intro s hs
  simpa [flux, bilinear, weightedPair] using seg.eqn 0 s hs

end PeriodicFlow
