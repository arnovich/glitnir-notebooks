import PeriodicFlow.TriadLate

/-! Late bursts on separated output octaves add without overlap, even
when their time intervals overlap. The resulting frequency ceiling
is independent of the Galerkin cutoff. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

def triadPrefix (N : ℝ) (u : ℝ → Spectrum) (H t : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    if 0 < frequency k ∧ frequency k ≤ H then
      triadInput N (velocity frequency (u t)) k ^ 2 / frequency k else 0

theorem triad_prefix_nonneg (N : ℝ) (u : ℝ → Spectrum) (H t : ℝ) :
    0 ≤ triadPrefix N u H t := by
  refine Finset.sum_nonneg fun k _ => ?_
  split
  · exact div_nonneg (sq_nonneg _) (frequency_nonneg _)
  · exact le_rfl

theorem triad_prefix_cont_at {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (N H : ℝ) :
    ContinuousOn (triadPrefix N u H) (Icc 0 T) := by
  unfold triadPrefix
  refine continuousOn_finsetSum _ fun k _ => ?_
  by_cases h : 0 < frequency k ∧ frequency k ≤ H
  · simp only [ite_eq_left h]
    have c : ContinuousOn (fun x => triadInput N (velocity frequency (u x)) k) (Icc 0 T) :=
      continuousOn_finsetSum _ fun q _ =>
        (continuousOn_const.mul (cut.path.vel.cont (k-q)).norm).mul (cut.path.vel.cont q).norm
    exact (c.pow 2).div_const _
  simp only [ite_eq_right h]
  exact continuousOn_const

theorem triad_prefix_cont {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (H : ℝ) :
    ContinuousOn (triadPrefix (2^n) u H) (Icc 0 T) := by
  exact triad_prefix_cont_at cut _ H

theorem triad_prefix_add (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) {H R K : ℝ}
    (pos : 0 < H) (gap : H ≤ R) (top : 2*R ≤ K) :
    triadPrefix N u H t + triadLoad N u R t ≤ triadPrefix N u K t := by
  unfold triadPrefix triadLoad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have nonneg := div_nonneg
    (sq_nonneg (triadInput N (velocity frequency (u t)) k)) (frequency_nonneg k)
  split_ifs <;> grind

/-- Charge a new burst to the enlarged prefix. Its time interval can be
any subinterval of the one used to measure the previous prefix. -/
theorem triad_prefix_charge {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum}
    {T U V x y H R K : ℝ} (cut : LogCut (2^n) T Z u f)
    (hu : 0 ≤ U) (ux : U ≤ x) (xy : x ≤ y) (yv : y ≤ V) (vt : V ≤ T)
    (pos : 0 < H) (gap : H ≤ R) (top : 2*R ≤ K) :
    (∫ t in U..V, triadPrefix (2^n) u H t) + (∫ t in x..y, triadLoad (2^n) u R t) ≤
      ∫ t in U..V, triadPrefix (2^n) u K t := by
  have uv := ux.trans (xy.trans yv)
  have sub : Icc U V ⊆ Icc (0:ℝ) T := Icc_subset_Icc hu vt
  have partialInt (L : ℝ) :=
    ((triad_prefix_cont cut L).mono sub).intervalIntegrable_of_Icc (μ := volume) uv
  have octave := ((triad_load_cont cut R).mono sub).intervalIntegrable_of_Icc (μ := volume) uv
  have expand := intervalIntegral.integral_mono_interval ux xy yv
    (Eventually.of_forall (triad_load_nonneg _ _ _)) octave
  refine (add_le_add le_rfl expand).trans ?_
  rw [← intervalIntegral.integral_add (partialInt H) octave]
  exact intervalIntegral.integral_mono_on uv ((partialInt H).add octave) (partialInt K)
    (fun t _ => triad_prefix_add _ _ t pos gap top)

end PeriodicFlow
