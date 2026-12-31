import FullOrbit.LambdaWeights
import FullOrbit.ReflectCharge
import FullOrbit.ReflectConvolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Geometric content of the two scalar inequalities for the triple zero. Both tests are evaluated on ordered angular lags. -/

noncomputable section
namespace FullOrbit.Reflect
open Real Set MeasureTheory

variable {L d s y : ℝ} {X Y : Arc L} {A B C : ℝ → ℝ}

def reward (d u : ℝ) : ℝ := 2*ker u*lag (d-u)-3*conv u

def slack (d : ℝ) (A : ℝ → ℝ) (s : ℝ) : ℝ := lag d * A (d-s)-reward d (d-s)

/-- Pure scalar tests, independent of the two trajectories. -/
structure Estimates (d : ℝ) (A B C : ℝ → ℝ) : Prop where
  remainder : ∀ u ∈ Icc 0 d,
    2*ker u*conv (d-u) < C u * B u * conv d
  crossed : ∀ u ∈ Icc 0 d, ∀ v ∈ Icc u d,
    2*ker u*(lag (d-u)*ker (v-u)+3*conv (v-u)) <
      C u*((A u+A v)*lag d-reward d u-reward d v)

/-- Lag weights and lower bound on mean inverse radius. -/
structure Bounds (X Y : Arc L) (d : ℝ) (A B C : ℝ → ℝ) : Prop extends Estimates d A B C where
  ca : Continuous A
  cb : Continuous B
  wa : cost (m X Y) (fun s => A (d-s)) d < 1
  wb : cost (m X Y) (fun s => B (d-s)) d ≤ 1
  nn : ∀ u ∈ Icc 0 d, 0 ≤ B u
  floor : ∀ u ∈ Icc 0 d, C u ≤ rho X Y (d-u)

lemma slack_cont (d : ℝ) (ca : Continuous A) : Continuous (slack d A) := by
  unfold slack reward lag conv ker
  fun_prop

lemma conv_pos (hd : 0 < d) (hp : d < 2*π) : 0 < conv d := by
  rw [← conv_eq hd.le]
  have h := ker_pos (show 0 < d/2 by linarith) (by linarith)
  refine intervalIntegral.integral_pos hd
    ((ker_cont d).continuousOn.mul Lambda.cker.continuousOn)
    (fun s _ => mul_nonneg (ker_nn _) (ker_nn _))
    ⟨d/2, by constructor <;> linarith,?_⟩
  rw [sub_half]
  exact mul_pos h h

lemma conv_nn (hd : 0 ≤ d) : 0 ≤ conv d := by
  rw [← conv_eq hd]
  exact intervalIntegral.integral_nonneg hd (fun _ _ => mul_nonneg (ker_nn _) (ker_nn _))

lemma excess_nn (r : Shape d (excess X Y)) (hs : s ∈ Icc 0 d) :
    0 ≤ moment (excess X Y) s :=
  intervalIntegral.integral_nonneg hs.1
    (fun _ hx => mul_nonneg (ker_nn _) (r.nonneg _ ⟨hx.1,hx.2.trans hs.2⟩))

lemma rpos (X Y : Arc L) (hs : s ∈ Icc 0 L) : 0 < R X Y s := by
  have := X.pos s hs
  have := Y.pos s hs
  unfold R
  positivity

lemma factor {u a b r c : ℝ} (hc : 0 < c) (hr : 0 < r) (ha : 0 ≤ a)
    (h : r*c ≤ 2) (he : 2*ker u*a < c*b) : ker u*r*a ≤ b := by
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right
    ((mul_nonneg (mul_nonneg zero_le_two (ker_nn _)) ha).trans he.le) hc
  linarith only [mul_le_mul_of_nonneg_right h hb,mul_lt_mul_of_pos_left he hr]

namespace Bounds

variable (b : Bounds X Y d A B C)

include b

lemma floor_pos (hd : d ∈ Ioc 0 L) (hp : d < 2*π) (hs : s ∈ Icc 0 d) :
    0 < C (d-s) ∧ R X Y s * C (d-s) ≤ 2 := by
  have hu : d-s ∈ Icc 0 d := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hi : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans hd.2⟩
  have he := b.floor _ hu
  have h := b.remainder _ hu
  rw [sub_sub_cancel] at he h
  refine ⟨?_,(mul_le_mul_of_nonneg_left he (rpos X Y hi).le).trans (Lambda.radial X Y hi)⟩
  by_contra! h₀
  have n := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h₀
    (b.nn _ hu)) (conv_pos hd.1 hp).le
  exact not_lt.mpr (n.trans (mul_nonneg (mul_nonneg zero_le_two (ker_nn _)) (conv_nn hs.1))) h

lemma excess (hd : d ∈ Ioc 0 L) (hp : d < 2*π)
    (r : Shape d (Reflect.excess X Y)) (hs : s ∈ Icc 0 d) :
    ker (d-s)*R X Y s*moment (Reflect.excess X Y) s ≤
      moment (Reflect.excess X Y) d*B (d-s) := by
  have hu : d-s ∈ Icc 0 d := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have h := b.remainder _ hu
  rw [sub_sub_cancel,mul_assoc (C _)] at h
  obtain ⟨hc,hr⟩ := b.floor_pos hd hp hs
  have rp := rpos X Y (show s ∈ Icc 0 L from ⟨hs.1,hs.2.trans hd.2⟩)
  have he := factor hc rp (conv_nn hs.1) hr h
  have hh := transfer r hp hs
  rw [conv_eq hd.1.le,conv_eq hs.1] at hh
  have h₁ := mul_le_mul_of_nonneg_left hh (mul_nonneg (ker_nn (d-s)) rp.le)
  have h₂ := mul_le_mul_of_nonneg_left he (excess_nn r (right_mem_Icc.mpr hd.1.le))
  apply le_of_mul_le_mul_right _ (conv_pos hd.1 hp)
  linarith only [h₁,h₂]

lemma pair (hd : d ∈ Ioc 0 L) (hp : d < 2*π) (hs : s ∈ Icc 0 d) (hy : y ∈ Icc 0 s) :
    ker (d-s)*R X Y s*(lag s*ker (s-y)+3*conv (s-y)) ≤ slack d A s + slack d A y := by
  have hu : d-s ∈ Icc 0 d := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hv : d-y ∈ Icc (d-s) d := ⟨sub_le_sub_left hy.2 _,sub_le_self _ hy.1⟩
  have h := b.crossed _ hu _ hv
  rw [sub_sub_cancel,show d-y-(d-s) = s-y by ring] at h
  obtain ⟨hc,hr⟩ := b.floor_pos hd hp hs
  have rp := rpos X Y (show s ∈ Icc 0 L from ⟨hs.1,hs.2.trans hd.2⟩)
  have hn := add_nonneg
    (mul_nonneg (show 0 ≤ lag s from sub_nonneg.mpr (Real.sin_le hs.1)) (ker_nn (s-y)))
    (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (conv_nn (sub_nonneg.mpr hy.2)))
  unfold slack
  linarith only [factor hc rp hn hr h]

lemma slack_nn (hd : d ∈ Ioc 0 L) (hp : d < 2*π) (hs : s ∈ Icc 0 d) :
    0 ≤ slack d A s := by
  have hh := b.pair hd hp hs (right_mem_Icc.mpr hs.1)
  simp [ker,conv] at hh
  linarith

end Bounds
end FullOrbit.Reflect
