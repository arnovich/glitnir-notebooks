import PeriodicFlow.Regular
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-! The Banach space for the velocity fixed point uses a sum of suprema, so the
resulting solution comes with a single summable envelope throughout the interval. -/

noncomputable section
namespace PeriodicFlow
open Set
open scoped NNReal

abbrev PicardPath (G E : Type*) [NormedAddCommGroup E] (T : ℝ) :=
  ↥(lp (fun _ : G => C(Icc (0 : ℝ) T, E)) 1)

variable {G E : Type*} [NormedAddCommGroup E] {T : ℝ}

/-- Extend by zero off the interval where the fixed point is sought. -/
def pathValue (a : PicardPath G E T) (s : ℝ) (k : G) : E :=
  if hs : s ∈ Icc (0 : ℝ) T then a k ⟨s, hs⟩ else 0

theorem path_norm_sum (a : PicardPath G E T) : HasSum (fun k => ‖a k‖) ‖a‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) a

theorem path_regular (a : PicardPath G E T) : Regular T (pathValue a) := by
  constructor
  · intro k
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : (Icc (0 : ℝ) T).domRestrict (fun s => pathValue a s k) = ⇑(a k) := by
      funext s
      change pathValue a s k = _
      rw [pathValue, dite_eq_left s.2]
    rw [eq]
    exact (a k).continuous
  · refine ⟨fun k => ‖a k‖, fun _ => norm_nonneg _, (path_norm_sum a).summable, ?_⟩
    intro s hs k
    rw [pathValue, dite_eq_left hs]
    exact (a k).norm_coe_le_norm _

theorem path_sub (a b : PicardPath G E T) (s : ℝ) :
    pathValue (a - b) s = pathValue a s - pathValue b s := by
  funext k
  by_cases hs : s ∈ Icc (0 : ℝ) T
  · simp only [pathValue, hs, ↓reduceDIte, Pi.sub_apply]
    rfl
  · simp [pathValue, hs]

/-- Package a regular path without requiring an equation outside the interval. -/
theorem pack_path (a : ℝ → G → E) (ha : Regular T a) :
    ∃ b : PicardPath G E T, ∀ k, ∀ s ∈ Icc (0 : ℝ) T, pathValue b s k = a s k := by
  let c : G → C(Icc (0 : ℝ) T, E) := fun k => ⟨_, (ha.cont k).domRestrict⟩
  obtain ⟨f, hf0, hf, bound⟩ := ha.dom
  have hc : Summable fun k => ‖c k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => ((c k).norm_le (hf0 k)).mpr fun s => bound s s.2 k) hf
  have hm : Memℓp c 1 := by
    apply (memℓp_gen_iff (p := 1) (by simp)).mpr
    simpa using hc
  refine ⟨⟨c, hm⟩, ?_⟩
  intro k s hs
  rw [pathValue, dite_eq_left hs]
  rfl

theorem path_norm_bound (a : PicardPath G E T) {f : G → ℝ} {M : ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hf : HasSum f M)
    (bound : ∀ k, ∀ s ∈ Icc (0 : ℝ) T, ‖pathValue a s k‖ ≤ f k) : ‖a‖ ≤ M := by
  refine hasSum_le ?_ (path_norm_sum a) hf
  intro k
  apply ((a k).norm_le (hf0 k)).mpr
  intro s
  simpa only [pathValue, Subtype.coe_prop, ↓reduceDIte] using bound k s s.2

/-- A ball twice the size budget is preserved and the Picard map contracts there. -/
theorem path_fixed_point [CompleteSpace E] (F : PicardPath G E T → PicardPath G E T)
    (M : ℝ) (hM : 0 ≤ M) (hsmall : Real.sqrt T * (M + 1) ≤ 1 / 8)
    (size : ∀ a, ‖F a‖ ≤ M + Real.sqrt T * (‖a‖ * ‖a‖ / 2))
    (diff : ∀ a b, ‖F a - F b‖ ≤ Real.sqrt T * ((‖a‖ + ‖b‖) / 2 * ‖a - b‖)) :
    ∃ a, F a = a := by
  let R := 2 * (M + 1)
  have hR : 0 ≤ R := by unfold R; positivity
  have small : Real.sqrt T * R ≤ 1 / 4 := by
    unfold R
    linarith
  let ball := Metric.closedBall (0 : PicardPath G E T) R
  have mem (a : PicardPath G E T) : a ∈ ball ↔ ‖a‖ ≤ R := by
    simp [ball, Metric.mem_closedBall]
  have maps : MapsTo F ball ball := by
    intro a ha
    apply (mem _).mpr
    have le := (mem a).mp ha
    have h := mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) le)
      (Real.sqrt_nonneg T)
    have h' := mul_le_mul_of_nonneg_right small hR
    have er : R = 2 * (M + 1) := rfl
    linarith only [size a, h, h', er, hM]
  have contraction : ContractingWith (1 / 4 : ℝ≥0) (maps.restrict F ball ball) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    change dist (F a) (F b) ≤ ((1 / 4 : ℝ≥0) : ℝ) * dist (a : PicardPath G E T) b
    rw [dist_eq_norm, dist_eq_norm]
    norm_num
    refine (diff a b).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg T)) small
    linarith only [(mem _).mp a.2, (mem _).mp b.2]
  obtain ⟨a, _, fixed, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contraction
    ((mem 0).mpr (by simpa using hR)) (edist_ne_top _ _)
  exact ⟨a, fixed⟩

end PeriodicFlow
