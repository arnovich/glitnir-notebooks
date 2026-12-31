import PopulationNotebook

/-! # Numerical and boundary checks

All readable constants here are exact rational numbers. The examples
use the very same query time as the general theorem.
-/

namespace Population
open Set
noncomputable section

variable {l c T : ℝ} (w : Crossing l c T)
include w

/-- Two unknown locations per law. First and second raw moments can agree
to arbitrary classification loss. The third moment rules this out. -/
theorem two_times {ε : ℝ} (ep : 0 < ε) :
    (∃ p q : Mix, p.Supported (sides l c T) ∧ q.Supported (sides l c T) ∧
      p.size = 2 ∧ q.size = 2 ∧ Powers p q (report 1 T) 2 ∧
      1-ε < q.mean (tracking T) - p.mean (tracking T)) ∧
    (∀ p q : Mix, p.Supported (Icc l T) → q.Supported (Icc l T) →
      p.size ≤ 2 → q.size ≤ 2 → Powers p q (report 1 T) 3 →
      p.mean (tracking T) = q.mean (tracking T)) := by
  obtain ⟨yes,no⟩ := moment_threshold w (k := 0) le_rfl 1
  simp only [add_zero] at yes no
  exact ⟨no ε ep, fun p q a b m n d => yes p q a b m n d _⟩

theorem single_time {p q : Mix} (hp : p.Supported (Icc l T)) (hq : q.Supported (Icc l T))
    (ps : p.size ≤ 1) (qs : q.size ≤ 1) (agree : p.mean (report 1 T) = q.mean (report 1 T)) :
    p.mean (tracking T) = q.mean (tracking T) := by
  apply bounded_support (n := 0) w (k := 0) le_rfl hp hq ps qs
  intro j hj
  change j ≤ 1 at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp [Mix.const]
  simpa only [add_zero, pow_one] using agree

theorem no_observations {ε : ℝ} (ep : 0 < ε) :
    ∃ p q : Mix, OnSides l c T 0 p q ∧
      1-ε < q.mean (tracking T) - p.mean (tracking T) := by
  obtain ⟨p,q,s,_,gap⟩ := w.ambiguity Survey.done trivial ep
  exact ⟨p,q,s,gap⟩

theorem exact_edge : score 0 c T c = 0 ∧ tracking T c = 1 := by
  rw [w.score_label (k := 0) le_rfl w.cut, Crossing.score_zero]
  norm_num

def Eight (l c T k d : ℝ) : Prop :=
  (∃ p : Mix, Empirical 8 p ∧ p.Supported (Icc l T) ∧ ReporterData k c T d p ∧
    p.mean (tracking T) = 1/8) ∧
  (∃ p : Mix, Empirical 8 p ∧ p.Supported (Icc l T) ∧ ReporterData k c T d p ∧
    p.mean (tracking T) = 7/8)

/-- Total reporter, with distance from its threshold at least
0.0000125. Actual free distance is at least 0.00005. -/
theorem total_eight : Eight l c T 0 (1/80000) ∧
    (∀ p : Mix, p.Supported (Icc l T) → ReporterData 0 c T (1/80000) p →
      ∀ i, 1/20000 ≤ |free T (p.time i)-9/5|) := by
  refine ⟨(w.exact_reporter le_rfl (by norm_num : (0 : ℝ) < 1/80000)
    (by norm_num [cost])).2, ?_⟩
  intro p off data i
  linarith only [w.clearance le_rfl off data i]

/-- Brighter reporter. Both extremes occur with identical mean
and variance. A single clipped mean distinguishes them even with
per-reading score errors up to 0.0005. -/
theorem bright_eight :
    Eight l c T (1/2) (1/400) ∧
    (∀ p : Mix, p.Supported (Icc l T) → ReporterData (1/2) c T (1/400) p →
      (∀ i, 1/350 ≤ |free T (p.time i)-9/5|) ∧
      (∀ z : Probe, (∀ i, |z (p.time i)-score (1/2) c T (p.time i)| ≤ 1/2000) →
        p.mean (fun u => ramp (1/500) (z u)) = p.mean (tracking T))) := by
  refine ⟨(w.exact_reporter (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) < 1/400) (by norm_num [cost])).2, ?_⟩
  intro p off data
  constructor
  · intro i
    linarith only [w.clearance (by norm_num) off data i]
  intro z err
  exact w.ramp_signal (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) off
    (fun i => by linarith only [(data.range i).1]) z err

end
end Population
