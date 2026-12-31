import SaltPulse.Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp

/-! # Exact travel times

The increasing clock Pᵥ(x) runs at unit speed under constant forcing v².
A leg of any duration exists because the continuation is bounded. Within
the physical range we can read its clock directly as atan(x/v)/v.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory

def primitive (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, g u

def delay (v x : ℝ) : ℝ := 1/(D x + v^2)

def P (v : ℝ) : ℝ → ℝ := primitive (delay v)

def travel (v x : ℝ) : ℝ := Real.arctan (x/v)/v

theorem primitive_deriv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (primitive g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem primitive_strict {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ x, 0 < g x) :
    StrictMono (primitive g) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(primitive_deriv hg x).deriv]
  exact h x

variable {b k v z T : ℝ} {x q : ℝ → ℝ}

theorem den_pos (hv : 0 < v) (x : ℝ) : 0 < D x + v^2 :=
  add_pos_of_nonneg_of_pos (D_nonneg x) (by positivity)

theorem delay_cont (hv : 0 < v) : Continuous (delay v) :=
  continuous_const.div (D_cont.add continuous_const) (fun x => (den_pos hv x).ne')

theorem delay_pos (hv : 0 < v) (x : ℝ) : 0 < delay v x :=
  one_div_pos.mpr (den_pos hv x)

theorem P_strict (hv : 0 < v) : StrictMono (P v) :=
  primitive_strict (delay_cont hv) (delay_pos hv)

theorem travel_deriv (hv : 0 < v) (z : ℝ) :
    HasDerivAt (travel v) (1/(z^2 + v^2)) z := by
  have H := ((hasDerivAt_id' z).div_const v).arctan.div_const v
  convert H using 1
  · rfl
  field_simp
  ring

theorem P_eq (hv : 0 < v) (hz : z ∈ Icc (-4:ℝ) 4) : P v z = travel v z := by
  have h : ∀ u ∈ uIcc (0:ℝ) z, HasDerivAt (travel v) (delay v u) u := by
    intro u hu
    rw [delay,D_eq (uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-4:ℝ) 4) hz hu)]
    exact travel_deriv hv u
  rw [P,primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((delay_cont hv).intervalIntegrable _ _)]
  simp [travel]

@[simp] theorem travel_zero (v : ℝ) : travel v 0 = 0 := by simp [travel]

@[simp] theorem travel_neg (v z : ℝ) : travel v (-z) = -travel v z := by
  simp [travel,neg_div,Real.arctan_neg]

theorem travel_strict (hv : 0 < v) : StrictMono (travel v) := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(travel_deriv hv z).deriv]
  positivity

theorem travel_cont (hv : 0 < v) : Continuous (travel v) :=
  continuous_iff_continuousAt.mpr fun z => (travel_deriv hv z).continuousAt

/-- Composition with any clock having a continuous rate is absolutely continuous
on the interval, even if the pulse jumps. -/
theorem Solution.compose_ac (h : Solution T q x) {g : ℝ → ℝ} (hg : Continuous g) :
    AbsolutelyContinuousOnInterval (primitive g ∘ x) 0 T := by
  have smooth : ContDiff ℝ 1 (primitive g) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun z => (primitive_deriv hg z).differentiableAt,?_⟩
    rw [show deriv (primitive g) = g from funext (fun z => (primitive_deriv hg z).deriv)]
    exact hg
  obtain ⟨m,hm⟩ := h.ac.exists_bound
  obtain ⟨K,hK⟩ := smooth.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (-m) m) isCompact_Icc
  apply hK.comp_absolutelyContinuousOnInterval _ h.ac
  intro t ht
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hm t ht)

/-- Integrate a nonlinear clock against the actual solution. -/
theorem Solution.clock (h : Solution T q x) {g : ℝ → ℝ} (hg : Continuous g)
    {a c : ℝ} (ha : a ∈ Icc 0 T) (hc : c ∈ Icc 0 T) :
    primitive g (x c) - primitive g (x a) =
      ∫ t in a..c, g (x t) * (D (x t) + q t) := by
  have U := uIcc_subset_Icc ha hc
  have ac := (h.compose_ac hg).mono (c:=a) (d:=c)
    (by rw [uIcc_of_le (ha.1.trans ha.2)]; exact U)
  rw [← show ∫ t in a..c, deriv (primitive g ∘ x) t =
    primitive g (x c) - primitive g (x a) from ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h.ode] with t ht hu
  exact ((primitive_deriv hg _).comp t (ht (U (uIoc_subset_uIcc hu)))).deriv

/-- The switch values of the driver need not match either neighboring interval. -/
theorem Solution.leg (h : Solution T q x) (hv : 0 < v) {a c : ℝ}
    (ha : a ∈ Icc 0 T) (hc : c ∈ Icc 0 T) (hac : a ≤ c)
    (flat : ∀ t ∈ Ioo a c, q t = v^2) :
    P v (x c) - P v (x a) = c - a := by
  rw [P, h.clock (delay_cont hv) ha hc]
  have F : (∫ t in a..c, delay v (x t) * (D (x t) + q t)) = ∫ _ in a..c, (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have ne : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff]
    filter_upwards [ne] with t ht hu
    rw [uIoc_of_le hac] at hu
    rw [flat t ⟨hu.1,hu.2.lt_of_ne ht⟩,delay,one_div,inv_mul_cancel₀ (den_pos hv _).ne']
  rw [F,intervalIntegral.integral_const,smul_eq_mul,mul_one]

#print axioms Solution.leg
end SaltPulse
