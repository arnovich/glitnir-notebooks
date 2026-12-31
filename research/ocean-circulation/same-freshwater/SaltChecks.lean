import SaltNotebook

/-! Regressions fixed independently of the notebook statements. -/
open SaltPulse

example (T : ℝ) (hT : 0 ≤ T) (q : ℝ → ℝ)
    (hq : IntervalIntegrable q MeasureTheory.volume 0 T) :
    ∃ x, Solution T q x ∧ ∀ y, Solution T q y → Set.EqOn x y (Set.Icc 0 T) :=
  well_posed hT hq

example :
    ∃ T : ℝ, 0 < T ∧ ∃ q p x y : ℝ → ℝ,
      Solution T q x ∧ Solution T p y ∧
      (∫ t in (0:ℝ)..T, q t) = (∫ t in (0:ℝ)..T, p t) ∧
      x T = 32/13 ∧ y T = 23/31 :=
  Notebook.equal_exposures

open Set Filter
open scoped Topology

/-- At the critical high-only duration every input ends exactly on the boundary. -/
theorem high_only_boundary {b k : ℝ} (hb : 0 < b) (hk : b < k)
    {q x y : ℝ → ℝ} (a : Admissible b k 0 (2*travel k 1) q)
    (h : Run (0+2*travel k 1) q x y) :
    x (0+2*travel k 1) = 1 ∧ ∀ t : ℝ, 0 ≤ t → salt (y t) = 5/8 := by
  have P := (travel_strict (hb.trans hk)).monotone (show (0:ℝ) ≤ 1 by norm_num)
  rw [travel_zero] at P
  obtain ⟨_,A,B,_⟩ := full_thresholds hb hk (le_refl 0)
    (show 0 ≤ 2*travel k 1 by linarith) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    (by ring) (show (0:ℝ) ∈ Icc 0 1 by norm_num) (by simp)
  have L := B.mpr (by simp) _ _ a h.pulse
  have U : x (0+2*travel k 1) ≤ 1 :=
    le_of_not_gt fun H => (lt_irrefl _ (A.mp ⟨q,x,a,h.pulse,H⟩))
  exact ⟨le_antisymm U L,h.at_edge (le_antisymm U L)⟩

/-- At the critical low-only duration touching and reversing still differ. -/
theorem low_only_boundary {b k : ℝ} (hb : 0 < b) (hk : b < k)
    {q x : ℝ → ℝ} (a : Admissible b k (2*travel b 1) 0 q)
    (h : Pulse (2*travel b 1+0) q x) :
    x (2*travel b 1+0) = 1 := by
  have P := (travel_strict hb).monotone (show (0:ℝ) ≤ 1 by norm_num)
  rw [travel_zero] at P
  obtain ⟨_,A,B,_⟩ := full_thresholds hb hk (show 0 ≤ 2*travel b 1 by linarith) (le_refl 0)
    (show (0:ℝ) ∈ Icc 0 1 by norm_num) (by simp)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) rfl
  have L := B.mpr (by simp) _ _ a h
  have U : x (2*travel b 1+0) ≤ 1 :=
    le_of_not_gt fun H => (by simpa using A.mp ⟨q,x,a,h,H⟩)
  exact le_antisymm U L

/-- A zero-time pulse is well posed and stays at the initial equilibrium. -/
example (q : ℝ → ℝ) (a : Admissible (1/2) 1 0 0 q) :
    ∃ x y, Run 0 q x y ∧ salt (x 0) = 3/8 := by
  obtain ⟨x,y,h,_⟩ := run_well_posed (by norm_num) a
  rw [zero_add] at h
  exact ⟨x,y,h,by rw [h.pulse.start]; norm_num [salt]⟩

example : forcing (-1) = 15/64 ∧ forcing ((1/2)^2) = 65/256 ∧
    forcing (1^2) = 17/64 ∧ (1:ℝ) < reversedSalt :=
  ⟨by norm_num [forcing],by norm_num [forcing],by norm_num [forcing],reversedSalt_gt⟩

example : (21:ℝ)/26 > 5/8 ∧ (21:ℝ)/26 < 1 ∧ (147:ℝ)/248 < 5/8 :=
  by norm_num

example :
    Reversal Example.horizon Example.highMiddle ∧ ¬ Reversal Example.horizon Example.highEdges := by
  obtain ⟨x,u,h,g,A,B⟩ := Example.pair
  have H := forward_pulse Example.horizon_pos.le
    (fun t ht => (sq_nonneg _).trans (Example.middle_input.bounds t ht).1) h (by linarith)
  have G := forward_pulse Example.horizon_pos.le
    (fun t ht => (sq_nonneg _).trans (Example.edges_input.bounds t ht).1) g (by linarith)
  exact ⟨(reversal_iff Example.horizon_pos.le Example.middle_input H).mpr (by change 1 < x Example.horizon; linarith),
    fun U => (show ¬ 1 < u Example.horizon by linarith)
      ((reversal_iff Example.horizon_pos.le Example.edges_input G).mp U)⟩
