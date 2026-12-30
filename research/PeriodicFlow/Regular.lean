import PeriodicFlow.Flux
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Continuity per mode and a summable envelope on each closed time interval. -/

namespace PeriodicFlow
open Set

variable {G E : Type*} [NormedAddCommGroup E] {T : ℝ} {a b : ℝ → G → E}

/-- A time-independent majorant controls every mode up to the given endpoint. -/
structure Regular (T : ℝ) (a : ℝ → G → E) : Prop where
  cont : ∀ k, ContinuousOn (fun s => a s k) (Icc 0 T)
  dom : ∃ f : G → ℝ, (∀ k, 0 ≤ f k) ∧ Summable f ∧
    ∀ s ∈ Icc (0 : ℝ) T, ∀ k, ‖a s k‖ ≤ f k

theorem Regular.series (ha : Regular T a) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    Summable fun k => ‖a s k‖ := by
  obtain ⟨_, _, hf, bound⟩ := ha.dom
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (bound s hs) hf

theorem Regular.total (ha : Regular T a) :
    ContinuousOn (fun s => mass (a s)) (Icc 0 T) := by
  obtain ⟨_, _, hf, bound⟩ := ha.dom
  refine continuousOn_tsum (fun k => (ha.cont k).norm) hf ?_
  intro k s hs
  rw [norm_norm]
  exact bound s hs k

theorem Regular.add (ha : Regular T a) (hb : Regular T b) :
    Regular T (fun s => a s + b s) := by
  obtain ⟨f, hf0, hf, boundA⟩ := ha.dom
  obtain ⟨g, hg0, hg, boundB⟩ := hb.dom
  refine ⟨fun k => (ha.cont k).add (hb.cont k),
    fun k => f k + g k, fun k => add_nonneg (hf0 k) (hg0 k), hf.add hg, ?_⟩
  intro s hs k
  exact (norm_add_le _ _).trans (add_le_add (boundA s hs k) (boundB s hs k))

theorem Regular.sub (ha : Regular T a) (hb : Regular T b) :
    Regular T (fun s => a s - b s) := by
  obtain ⟨f, hf0, hf, boundA⟩ := ha.dom
  obtain ⟨g, hg0, hg, boundB⟩ := hb.dom
  refine ⟨fun k => (ha.cont k).sub (hb.cont k),
    fun k => f k + g k, fun k => add_nonneg (hf0 k) (hg0 k), hf.add hg, ?_⟩
  intro s hs k
  exact (norm_sub_le _ _).trans (add_le_add (boundA s hs k) (boundB s hs k))

variable [InnerProductSpace ℂ E]

theorem Regular.heatFlow (a : G → E) (ha : Summable fun k => ‖a k‖) (T : ℝ) :
    Regular T (heat a) := by
  refine ⟨fun k => ?_, fun k => ‖a k‖, fun _ => norm_nonneg _, ha, ?_⟩
  · unfold heat
    fun_prop
  · intro s hs k
    rw [heat, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))

variable [AddCommGroup G] [DecidableEq G]

private theorem pair_continuous (ha : Regular T a) (n : G → E) (k p : G) :
    ContinuousOn (fun s => weightedPair n (a s) (a s) k p) (Icc 0 T) := by
  by_cases hk : k = 0
  · simp only [weightedPair, hk, ↓reduceIte]
    exact continuousOn_const
  simp only [weightedPair, hk, ↓reduceIte, leray]
  have hp := ha.cont p
  have hq := ha.cont (k - p)
  fun_prop

/-- The same envelope controls all times in each convolution fiber. -/
theorem Regular.accel [CompleteSpace E] (ha : Regular T a) (n : G → E)
    (hn : ∀ k ≠ 0, ‖n k‖ = 1) : Regular T (fun s => flux n (a s)) := by
  obtain ⟨f, hf0, hf, boundA⟩ := ha.dom
  let index := (Equiv.prodComm G G).trans ((Equiv.refl G).prodShear Equiv.subRight)
  let bound : G × G → ℝ := fun z => f z.2 * f (z.1 - z.2) / 2
  have hb : Summable bound :=
    (index.summable_iff.mpr (hf.mul_of_nonneg hf hf0 hf0)).div_const 2
  have hb0 : 0 ≤ bound := fun _ => div_nonneg (mul_nonneg (hf0 _) (hf0 _)) (by norm_num)
  obtain ⟨fibers, outer⟩ := (summable_prod_of_nonneg hb0).mp hb
  have perPair (k p : G) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      ‖weightedPair n (a s) (a s) k p‖ ≤ bound (k, p) := by
    by_cases hk : k = 0
    · rw [weightedPair, ite_eq_left hk, norm_zero]
      exact hb0 _
    rw [weightedPair, ite_eq_right hk]
    exact (leray_average (hn k hk) _ _).trans
      (div_le_div_of_nonneg_right (mul_le_mul (boundA s hs p) (boundA s hs (k - p))
        (norm_nonneg _) (hf0 _)) (by norm_num))
  constructor
  · intro k
    exact continuousOn_const.smul
      (continuousOn_tsum (pair_continuous ha n k) (fibers k) (perPair k))
  · refine ⟨fun k => ∑' p, bound (k, p), fun k => tsum_nonneg (fun _ => hb0 _), outer, ?_⟩
    intro s hs k
    rw [flux_norm, bilinear]
    have hm := fun p => perPair k p s hs
    have hu := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (fibers k)
    exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum hm (fibers k))

end PeriodicFlow
