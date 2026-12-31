import SaltPulse.Ocean
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt

/-!
# What happens when the original forcing returns?

At baseline q = −1 the forward equilibria are −1 and 1, and the reverse
equilibrium is √31. We trap every release in an interval on its own side
of the unstable equilibrium, then prove exponential bounds on squared error.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory
open scoped NNReal

abbrev Release (i T : ℝ) (x : ℝ → ℝ) := Evolution ocean i T (fun _ => -1) x

variable {i d e T : ℝ} {x : ℝ → ℝ}

theorem release_well_posed (hi : -1 ≤ i) (hT : 0 ≤ T) :
    ∃ x, Release i T x ∧ ∀ y, Release i T y → EqOn x y (Icc 0 T) := by
  let M := max 8 i
  have K : 8 ≤ M := le_max_left _ _
  apply ocean_well_posed K hT ⟨hi,le_max_right _ _⟩ intervalIntegrable_const
  intro t _
  exact ⟨le_rfl,by nlinarith⟩

/-- Inward signs are needed only at the two walls. Existence for a projected
field, trapping and uniqueness transfer the result to the original field. -/
theorem invariant (hT : 0 ≤ T) (hd : -1 ≤ d) (hi : i ∈ Icc d e)
    (lo : 1 ≤ ocean d) (up : ocean e ≤ 1) (h : Release i T x) :
    ∀ t ∈ Icc 0 T, x t ∈ Icc d e := by
  let M := max 8 e
  have m : 8 ≤ M := le_max_left _ _
  obtain ⟨K,L,lip,cap⟩ := regular m
  let cut (y : ℝ) := min (max y d) e
  have c : LipschitzWith 1 cut := (LipschitzWith.id.max_const d).min_const e
  let F := (ocean ∘ clip M) ∘ cut
  have eq (y : ℝ) : F y = ocean (cut y) := by
    have H : cut y ∈ Icc (-1:ℝ) M :=
      ⟨le_min (hd.trans (le_max_right _ _)) (hd.trans (hi.1.trans hi.2)),
        (min_le_right _ _).trans (le_max_right _ _)⟩
    exact congrArg ocean (clip_fix H)
  obtain ⟨z,hz,_⟩ := solve i (lip.comp c) (M:=L) (fun u => cap (cut u)) hT
    (intervalIntegrable_const (c:=(-1:ℝ)))
  have S : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have low := hz.floor S (show d ≤ z 0 by rw [hz.start]; exact hi.1) (by
    intro t _ p
    change 0 ≤ F (z t) + -1
    rw [eq]
    unfold cut
    rw [max_eq_right p.le,min_eq_left (hi.1.trans hi.2)]
    linarith)
  have high := hz.ceiling S (show z 0 ≤ e by rw [hz.start]; exact hi.2) (by
    intro t _ p
    change F (z t) + -1 ≤ 0
    rw [eq]
    unfold cut
    rw [min_eq_right (p.le.trans (le_max_left _ _))]
    linarith)
  have J : Release i T z := by
    apply hz.replace
    intro t ht
    change F (z t) = ocean (z t)
    rw [eq]
    unfold cut
    rw [max_eq_left (low t ht),min_eq_left (high t ht)]
  obtain ⟨y,_,unique⟩ := release_well_posed (hd.trans hi.1) hT
  intro t ht
  rw [((unique x h).symm.trans (unique z J)) ht]
  exact ⟨low t ht,high t ht⟩

theorem release_deriv (hT : 0 ≤ T) (h : Release i T x) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (ocean (x t) - 1) (Icc 0 T) t := by
  let f := fun (_ u : ℝ) => ocean u - 1
  have s : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have c : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ) :=
    (ocean_cont.comp_continuousOn continuousOn_snd).sub continuousOn_const
  have eq : EqOn x (ODE.picard f 0 i x) (Icc 0 T) := by
    intro t ht
    have H := h.increment s ht
    rw [h.start] at H
    change x t = i + ∫ u in (0:ℝ)..t, ocean (x u) - 1
    simp only [sub_eq_add_neg] at H ⊢
    linarith
  intro t ht
  exact (ODE.hasDerivWithinAt_picard_Icc s c (h.cont hT) (fun _ _ => mem_univ _) i ht).congr_of_mem eq ht

/-- Quadratic error contracts as long as the vector field has the
displayed one-sided slope along the release. -/
theorem contracts (hT : 0 ≤ T) (h : Release i T x) (z a : ℝ)
    (slope : ∀ t ∈ Icc 0 T, a*(x t-z)^2 ≤ (z-x t)*(ocean (x t)-1)) :
    (x T-z)^2 ≤ (i-z)^2 * Real.exp (-(2*a*T)) := by
  let V (t : ℝ) := Real.exp (2*a*t)*(x t-z)^2
  let V' (t : ℝ) := Real.exp (2*a*t)*2*(a*(x t-z)^2 - (z-x t)*(ocean (x t)-1))
  have H (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt V (V' t) (Icc 0 T) t := by
    have d := (((hasDerivAt_id' t).const_mul (2*a)).exp.hasDerivWithinAt (s:=Icc 0 T)).mul
      (((release_deriv hT h t ht).sub_const z).pow 2)
    unfold V V'
    convert d using 1
    simp only [Pi.pow_apply]
    ring
  have A : AntitoneOn V (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (HasDerivWithinAt.continuousOn H)
      (f':=V') (fun t ht => (H t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (slope t (interior_subset ht)))
  have B := A ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT
  simp only [V,mul_zero,Real.exp_zero,one_mul,h.start] at B
  rw [Real.exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])

/-- On the forward side, the squared-error rate is at least 2(1−i). -/
theorem recover (hT : 0 ≤ T) (hi : -1 ≤ i) (hs : i < 1) (h : Release i T x) :
    (x T - (-1))^2 ≤ (i - (-1))^2 * Real.exp (-(2*(1-i)*T)) := by
  have box := invariant hT (le_refl (-1)) (show i ∈ Icc (-1) i from ⟨hi,le_rfl⟩)
    (by rw [ocean_low (by norm_num : (-1:ℝ) ≤ 4)]; norm_num)
    (by rw [ocean_low (by linarith : i ≤ 4)]; nlinarith) h
  apply contracts hT h
  intro t ht
  have m := (box t ht).2
  rw [ocean_low (by linarith : x t ≤ 4)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr m) (sq_nonneg (x t + 1))]

theorem root_range : 5 ≤ Real.sqrt 31 ∧ Real.sqrt 31 ≤ 6 := by
  have H := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 31)
  have L := Real.sqrt_nonneg 31
  constructor <;> nlinarith

/-- On the other side the trajectory approaches the reverse-flow equilibrium.
The estimate passes through x = 4, where the flow direction changes. -/
theorem reverse (hT : 0 ≤ T) (hi : 1 < i) (h : Release i T x) :
    (x T - Real.sqrt 31)^2 ≤
      (i - Real.sqrt 31)^2 * Real.exp (-(2*((min i 4 - 1)/6)*T)) := by
  let d := min i 4
  let e := max i 6
  have hd : 1 < d := lt_min hi (by norm_num)
  have hu : d ≤ 4 := min_le_right _ _
  have he : 6 ≤ e := le_max_right _ _
  have box := invariant hT (show -1 ≤ d by linarith)
    (show i ∈ Icc d e from ⟨min_le_left _ _,le_max_left _ _⟩)
    (by rw [ocean_low hu]; nlinarith)
    (by rw [ocean_high (by linarith : 4 ≤ e)]; nlinarith) h
  obtain ⟨lb,ub⟩ := root_range
  apply contracts hT h
  intro t ht
  have L := (box t ht).1
  change (d-1)/6 * (x t - Real.sqrt 31)^2 ≤ _
  rcases le_total (x t) 4 with p|p
  · rw [ocean_low p]
    have s : (d-1)/6 * (Real.sqrt 31 - x t) ≤ x t^2-1 := by
      have U : Real.sqrt 31 - x t ≤ 6 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left U (by linarith : 0 ≤ d-1)]
    nlinarith only [mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ Real.sqrt 31 - x t)]
  · rw [ocean_high p,show 32 - x t^2 - 1 = (Real.sqrt 31 - x t)*(Real.sqrt 31 + x t) by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 31)]]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show (d-1)/6 ≤ Real.sqrt 31 + x t by linarith) (sq_nonneg (x t - Real.sqrt 31))]

#print axioms recover
#print axioms reverse
end SaltPulse
