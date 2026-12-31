/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.CubicNoiseSafety
public import Crossing.ScaleStep

/-!
# The exact probability of ever reaching a level

Stop the split chain on first reaching r. The capped scale function has
nearly constant expectation, so it bounds the discrete crossing probability
from both sides. The error vanishes with the mesh. Paths that have not
crossed are small after a long time, which closes the gap between the bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace GimleLean.Probability

open Stepped

section Chain

variable {D : Type*} {f : ℝ → D → ℝ} {r : ℝ}

/-- Freeze the state unless it lies strictly between zero and r. -/
private noncomputable def freeze (r : ℝ) (f : ℝ → D → ℝ) (x : ℝ) (d : D) : ℝ := by
  classical exact if 0 < x ∧ x < r then f x d else x

private theorem freeze_run (hf : ∀ x, 0 < x → x < r → ∀ d, 0 < f x d) {x₀ : ℝ} (h₀ : 0 < x₀)
    (d : ℕ → D) (n : ℕ) :
    0 < run (freeze r f) x₀ d n ∧
      ((∃ k ≤ n, r ≤ run f x₀ d k) → r ≤ run (freeze r f) x₀ d n) ∧
      ((¬ ∃ k ≤ n, r ≤ run f x₀ d k) → run (freeze r f) x₀ d n = run f x₀ d n) := by
  induction n with
  | zero =>
    refine ⟨h₀, ?_, fun _ => rfl⟩
    rintro ⟨k, hk, h⟩
    rwa [Nat.le_zero.mp hk] at h
  | succ n ih =>
    obtain ⟨hp, hh, he⟩ := ih
    by_cases hs : run (freeze r f) x₀ d n < r
    · have hno : ¬ ∃ k ≤ n, r ≤ run f x₀ d k := fun h => hs.not_ge (hh h)
      have hstep : run (freeze r f) x₀ d (n + 1) = run f x₀ d (n + 1) := by
        rw [run_succ, run_succ, ← he hno]
        exact ite_eq_left ⟨hp, hs⟩
      refine ⟨?_, ?_, fun _ => hstep⟩
      · rw [run_succ]
        exact (hf _ hp hs _).trans_eq (ite_eq_left ⟨hp, hs⟩).symm
      · rintro ⟨k, hk, h⟩
        rcases Nat.le_succ_iff.mp hk with hk | rfl
        · exact absurd ⟨k, hk, h⟩ hno
        · rwa [hstep]
    · have hstep : run (freeze r f) x₀ d (n + 1) = run (freeze r f) x₀ d n := by
        rw [run_succ]
        exact ite_eq_right fun h => hs h.2
      refine ⟨by rwa [hstep], fun _ => by rw [hstep]; exact not_lt.mp hs, fun hno => ?_⟩
      have hno' : ¬ ∃ k ≤ n, r ≤ run f x₀ d k := fun ⟨k, hk, h⟩ => hno ⟨k, hk.trans n.le_succ, h⟩
      exact absurd ⟨n, n.le_succ, (not_lt.mp hs).trans_eq (he hno')⟩ hno

variable [MeasurableSpace D] {law : Measure D} [IsProbabilityMeasure law]

private theorem freeze_measurable (hf : Measurable (fun p : ℝ × D => f p.1 p.2)) :
    Measurable (fun p : ℝ × D => freeze r f p.1 p.2) := by
  classical
  unfold freeze
  refine Measurable.ite ?_ hf measurable_fst
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)

/-- A bounded function whose expectation moves by at most β per step moves
by at most nβ in n steps of the frozen chain. -/
private theorem freeze_expectation (hf : Measurable (fun p : ℝ × D => f p.1 p.2))
    {V : ℝ → ℝ} (hV : Measurable V) {M β : ℝ} (hV₀ : ∀ x, 0 ≤ V x) (hM : ∀ x, V x ≤ M)
    (hβ : 0 ≤ β)
    (hstep : ∀ x, 0 < x → x < r → |(∫ d, V (f x d) ∂law) - V x| ≤ β) (x₀ : ℝ) (n : ℕ) :
    |(∫ d, V (run (freeze r f) x₀ d n) ∂pathMeasure law) - V x₀| ≤ n * β := by
  have hfm := freeze_measurable (r := r) hf
  have hW : Measurable (fun x => ENNReal.ofReal (V x)) := hV.ennreal_ofReal
  have hb {Ω : Type _} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
      (hX : Measurable X) : Integrable (fun ω => V (X ω)) μ :=
    Integrable.of_bound (hV.comp hX).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV₀ _)]; exact hM _)
  have hone (x : ℝ) : |(∫ d, V (freeze r f x d) ∂law) - V x| ≤ β := by
    by_cases h : 0 < x ∧ x < r
    · simp only [freeze, ite_eq_left h]
      exact hstep x h.1 h.2
    · simp only [freeze, ite_eq_right h, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
      exact hβ
  induction n with
  | zero => simp
  | succ n ih =>
    have hrun := measurable_run hfm x₀
    have hIm : Measurable (fun x => ∫ d, V (freeze r f x d) ∂law) :=
      ((hV.comp hfm).stronglyMeasurable.integral_prod_right').measurable
    have hI₀ (x : ℝ) : 0 ≤ ∫ d, V (freeze r f x d) ∂law := integral_nonneg fun _ => hV₀ _
    have hI₁ (x : ℝ) : (∫ d, V (freeze r f x d) ∂law) ≤ M := by
      refine (integral_mono (hb law (hfm.comp measurable_prodMk_left)) (integrable_const M)
        fun _ => hM _).trans_eq (by simp)
    have hi : Integrable (fun d => ∫ e, V (freeze r f (run (freeze r f) x₀ d n) e) ∂law)
        (pathMeasure law) :=
      Integrable.of_bound (hIm.comp (hrun n)).aestronglyMeasurable M (ae_of_all _ fun d => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hI₀ _)]; exact hI₁ _)
    have hsucc : (∫ d, V (run (freeze r f) x₀ d (n + 1)) ∂pathMeasure law) =
        ∫ d, (∫ e, V (freeze r f (run (freeze r f) x₀ d n) e) ∂law) ∂pathMeasure law := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hV₀ _)
        (hV.comp (hrun _)).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hI₀ _)
        (hIm.comp (hrun n)).aestronglyMeasurable, lintegral_run_succ law hfm x₀ hW n]
      congr 1
      refine lintegral_congr fun d => ?_
      exact (ofReal_integral_eq_lintegral_ofReal
        (f := fun e => V (freeze r f (run (freeze r f) x₀ d n) e))
        (hb law (hfm.comp measurable_prodMk_left)) (ae_of_all _ fun _ => hV₀ _)).symm
    have hd : |(∫ d, V (run (freeze r f) x₀ d (n + 1)) ∂pathMeasure law) -
        ∫ d, V (run (freeze r f) x₀ d n) ∂pathMeasure law| ≤ β := by
      rw [hsucc, ← integral_sub hi (hb _ (hrun n))]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono (hi.sub (hb _ (hrun n))).abs (integrable_const β)
        fun d => hone _).trans_eq (by simp)
    have := (abs_sub_le _ _ _).trans (add_le_add hd ih)
    push_cast
    linarith

end Chain

/-- The split path is below the exponential of its accumulated input
as long as it has stayed below r. -/
private theorem split_run_le {r : ℝ} {h : ℝ≥0} (hh : (h : ℝ) * r ^ 2 ≤ 1) (d : ℕ → ℝ) (n : ℕ)
    (hs : ¬ ∃ k ≤ n, r ≤ run (splitStep (fun x => x ^ 3) h) 1 d k) :
    0 < run (splitStep (fun x => x ^ 3) h) 1 d n ∧
      run (splitStep (fun x => x ^ 3) h) 1 d n ≤
        Real.exp ((∑ k ∈ Finset.range n, d k) - 3 * (n * (h : ℝ)) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hp, hle⟩ := ih fun ⟨k, hk, h⟩ => hs ⟨k, hk.trans n.le_succ, h⟩
    have hr : run (splitStep (fun x => x ^ 3) h) 1 d n < r :=
      lt_of_not_ge fun h => hs ⟨n, n.le_succ, h⟩
    rw [run_succ]
    refine ⟨splitStep_pos hp hr hh, ?_⟩
    have hF : 0 < dampedFactor h (d n) := by unfold dampedFactor geometricFactor; positivity
    have hx : 0 ≤ (h : ℝ) * run (splitStep (fun x => x ^ 3) h) 1 d n ^ 3 := by positivity
    calc splitStep (fun x => x ^ 3) h _ (d n)
        ≤ Real.exp ((∑ k ∈ Finset.range n, d k) - 3 * (n * (h : ℝ)) / 2) * dampedFactor h (d n) :=
          mul_le_mul_of_nonneg_right (by linarith) hF.le
      _ = _ := by
        unfold dampedFactor geometricFactor
        rw [← Real.exp_add, ← Real.exp_add, Finset.sum_range_succ]
        congr 1
        push_cast
        ring

/-- Two-sided estimate for the discrete crossing probability. -/
theorem split_crossing {r R : ℝ} (hr : 1 < r) (hR : r < R) :
    ∃ C, 0 ≤ C ∧ ∀ (h : ℝ≥0) (n : ℕ), (h : ℝ) ≤ 1 → 2 * (h : ℝ) * r ^ 2 ≤ 1 →
      let p := (pathMeasure (gaussianReal 0 h)).real
        {d | ∃ k ≤ n, r ≤ run (splitStep (fun x => x ^ 3) h) 1 d k}
      let tail := (pathMeasure (gaussianReal 0 h)).real
        {d | n * (h : ℝ) / 2 ≤ ∑ k ∈ Finset.range n, d k}
      cubicScale r * p ≤ cubicScale 1 + n * (C * ((h : ℝ) * √h)) ∧
      cubicScale 1 ≤ cubicScale R * p + cubicScale (Real.exp (-(n * (h : ℝ)))) +
        cubicScale R * tail + n * (C * ((h : ℝ) * √h)) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hR₀ : 0 < R := hr₀.trans hR
  obtain ⟨C, hC, hstep⟩ := capped_step hr₀ hR
  refine ⟨C, hC, ?_⟩
  intro h n h₁ hh p tail
  let f := splitStep (fun x => x ^ 3) h
  let μ := pathMeasure (gaussianReal 0 h)
  have hh' : (h : ℝ) * r ^ 2 ≤ 1 := by nlinarith [mul_nonneg h.coe_nonneg (sq_nonneg r)]
  have hf : Measurable (fun q : ℝ × ℝ => f q.1 q.2) := by
    unfold f splitStep dampedFactor geometricFactor
    fun_prop
  have hE := freeze_expectation (law := gaussianReal 0 h) hf (cappedScale_measurable R)
    (cappedScale_nonneg hR₀.le) (cappedScale_le hR₀.le) (by positivity)
    (fun x hx hxr => hstep h h₁ hh x hx hxr) 1 n
  rw [cappedScale_eq zero_le_one (hr.trans hR).le, abs_le] at hE
  let A := {d : ℕ → ℝ | ∃ k ≤ n, r ≤ run f 1 d k}
  let E := {d : ℕ → ℝ | n * (h : ℝ) / 2 ≤ ∑ k ∈ Finset.range n, d k}
  have hA : MeasurableSet A := by
    have he : A = ⋃ k ∈ Finset.range (n + 1), {d | r ≤ run f 1 d k} := by
      ext d; simp [A]
    rw [he]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_le measurable_const (measurable_run hf 1 k)
  have hEm : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have hgm := (cappedScale_measurable R).comp
    (measurable_run (freeze_measurable (r := r) hf) 1 n)
  have hgi : Integrable (fun d => cappedScale R (run (freeze r f) 1 d n)) μ :=
    Integrable.of_bound hgm.aestronglyMeasurable (cubicScale R) (ae_of_all _ fun d => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cappedScale_nonneg hR₀.le _)]
      exact cappedScale_le hR₀.le _)
  have hfr := freeze_run (f := f) (r := r) (x₀ := 1)
    (fun x hx hxr d => splitStep_pos hx hxr hh') zero_lt_one
  have hiA : Integrable (A.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hA
  have hiE : Integrable (E.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hEm
  have hpA : ∫ d, A.indicator (fun _ => (1 : ℝ)) d ∂μ = p := integral_indicator_one hA
  have hpE : ∫ d, E.indicator (fun _ => (1 : ℝ)) d ∂μ = tail := integral_indicator_one hEm
  constructor
  · have hle : cubicScale r * p ≤ ∫ d, cappedScale R (run (freeze r f) 1 d n) ∂μ := by
      rw [← hpA, ← integral_const_mul]
      refine integral_mono (hiA.const_mul _) hgi fun d => ?_
      by_cases hd : d ∈ A
      · simp only [Set.indicator_of_mem hd, mul_one]
        rw [← cappedScale_eq hr₀.le hR.le]
        exact cappedScale_mono hR₀.le ((hfr d n).2.1 hd)
      · simp only [Set.indicator_of_notMem hd, mul_zero]
        exact cappedScale_nonneg hR₀.le _
    linarith [hE.2]
  · have hle : ∫ d, cappedScale R (run (freeze r f) 1 d n) ∂μ ≤
        cubicScale R * p + cubicScale R * tail + cubicScale (Real.exp (-(n * (h : ℝ)))) := by
      have hc : ∫ _, cubicScale (Real.exp (-(n * (h : ℝ)))) ∂μ =
          cubicScale (Real.exp (-(n * (h : ℝ)))) := by simp
      rw [← hpA, ← hpE, ← hc, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hiA.const_mul _) (hiE.const_mul _),
        ← integral_add ((hiA.const_mul _).fun_add (hiE.const_mul _)) (integrable_const _)]
      refine integral_mono hgi
        (((hiA.const_mul _).fun_add (hiE.const_mul _)).fun_add (integrable_const _)) fun d => ?_
      have hSR := (cubicScale_pos hR₀).le
      have hSe := (cubicScale_pos (Real.exp_pos (-(n * (h : ℝ))))).le
      have hcap := cappedScale_le hR₀.le (run (freeze r f) 1 d n)
      have hiE₀ : 0 ≤ E.indicator (fun _ => (1 : ℝ)) d :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases hd : d ∈ A
      · simp only [Set.indicator_of_mem hd, mul_one]
        have := mul_nonneg hSR hiE₀
        linarith
      simp only [Set.indicator_of_notMem hd, mul_zero, zero_add]
      by_cases he : d ∈ E
      · simp only [Set.indicator_of_mem he, mul_one]
        linarith
      simp only [Set.indicator_of_notMem he, mul_zero, zero_add]
      rw [(hfr d n).2.2 hd]
      obtain ⟨hp, hl⟩ := split_run_le hh' d n hd
      have hrR : run f 1 d n ≤ R :=
        (lt_of_not_ge fun h => hd ⟨n, le_rfl, h⟩).le.trans hR.le
      rw [cappedScale_eq hp.le hrR]
      refine cubicScale_mono hp.le (hl.trans (Real.exp_le_exp.mpr ?_))
      have : ∑ k ∈ Finset.range n, d k < n * (h : ℝ) / 2 := not_le.mp he
      linarith
    linarith [hE.1]

end GimleLean.Probability
