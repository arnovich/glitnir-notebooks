import SAIF.Capacity

/-! # A unique critical capacity from early response bounds

Take the minimum free output between 0.25 and 0.9 after the switch. Two
estimates comparing different capacities at the same time also control this
minimum, although the times of minimum can be different. The resulting
strict decrease and continuity locate a unique contact capacity at the lower
band edge. Only bounds on the individual paths are needed after 0.9.
-/

namespace SAIF
open Set

/-- Comparison of two free-output paths for the same switch time. -/
def EarlyOrder (τ : ℝ) : Prop :=
  ∀ L M : ℝ, 0 ≤ L → L < M → M ≤ 36/100 → ∀ X Y,
    LoadBounds τ L X → LoadBounds τ M Y → ∀ s ∈ Icc (0 : ℝ) (9/10),
      (36/100*s - 38/100*s^2)*(M-L) ≤ X (τ+s) 1 - Y (τ+s) 1 ∧
        X (τ+s) 1 - Y (τ+s) 1 ≤ 622/1000*(M-L)

/-- These bounds leave only the lower edge between 0.25 and 0.9 to check. -/
def SmallWindow (τ : ℝ) : Prop :=
  ∀ L ∈ Icc (0 : ℝ) (36/100), ∀ X, LoadBounds τ L X →
    (∀ s ∈ Icc (0 : ℝ) (9/10), X (τ+s) 1 < 11/5) ∧
    (∀ s ∈ Icc (0 : ℝ) (1/4), 9/5 < X (τ+s) 1) ∧
    (∀ t ∈ Icc (τ+9/10) 100, X t 1 ∈ Ioo (9/5 : ℝ) (11/5))

/-- The transition concerns all nonnegative capacities and the full
post-switch horizon. At the critical capacity the closed band is respected. -/
def CriticalCapacity (τ c : ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ X, LoadBounds τ L X →
    (L < c → ∀ t ∈ Icc τ 100, X t 1 ∈ Ioo (9/5 : ℝ) (11/5)) ∧
    (L = c → (∀ t ∈ Icc τ 100, X t 1 ∈ Icc (9/5 : ℝ) (11/5)) ∧
      ∃ t ∈ Ioo (τ+1/4) (τ+9/10), X t 1 = 9/5) ∧
    (c < L → ∃ t ∈ Icc τ (τ+9/10), X t 1 < 9/5)

/-- The minimum value is shared by all solutions of this initial value problem.
The definition does not require the minimizing time to be unique. -/
def WindowMinimum (τ L m : ℝ) : Prop :=
  ∀ X, LoadBounds τ L X →
    (∀ s ∈ Icc (1/4 : ℝ) (9/10), m ≤ X (τ+s) 1) ∧
      ∃ s ∈ Icc (1/4 : ℝ) (9/10), X (τ+s) 1 = m

private theorem minimum_exists {τ L : ℝ} (hτ : τ ∈ Icc (14 : ℝ) 87) (hL : 0 ≤ L) :
    ∃ m, WindowMinimum τ L m := by
  obtain ⟨X, hX⟩ := load_exists τ L hτ hL
  have inside (s : ℝ) (hs : s ∈ Icc (1/4 : ℝ) (9/10)) : τ+s ∈ Icc τ 100 := by
    constructor <;> linarith [hs.1, hs.2, hτ.2]
  have cont : ContinuousOn (fun s => X (τ+s) 1) (Icc (1/4 : ℝ) (9/10)) :=
    (continuous_apply 1).comp_continuousOn (hX.run.right.continuous.comp
      (show ContinuousOn (fun s : ℝ => τ+s) _ from (continuous_const.add continuous_id).continuousOn)
      (fun s hs => inside s hs))
  obtain ⟨u, hu, least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) cont
  refine ⟨X (τ+u) 1, ?_⟩
  intro Y hY
  have pos : ∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + Y t 3 :=
    across (τ := τ) (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (hY.before t ht 3).1)
      (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (hY.after t ht 3).1)
  have eq (s : ℝ) (hs : s ∈ Icc (1/4 : ℝ) (9/10)) : X (τ+s) = Y (τ+s) :=
    hX.unique Y hY.run pos ⟨by linarith [hτ.1, hs.1], (inside s hs).2⟩
  refine ⟨?_, u, hu, by rw [eq u hu]⟩
  intro s hs
  rw [← eq s hs]
  exact least hs

/-- The concave lower comparison has its smaller endpoint at 0.9. -/
private theorem window_floor {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) (9/10)) :
    162/10000 ≤ 36/100*s - 38/100*s^2 := by
  have prod := mul_nonneg (sub_nonneg.mpr hs.2)
    (show 0 ≤ 38/100*s - 18/1000 by linarith [hs.1])
  linarith

private theorem minimum_change {τ : ℝ} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (order : EarlyOrder τ) {m : ℝ → ℝ}
    (hm : ∀ L ∈ Icc (0 : ℝ) (36/100), WindowMinimum τ L (m L))
    (L M : ℝ) (hL : 0 ≤ L) (lt : L < M) (hM : M ≤ 36/100) :
    162/10000*(M-L) ≤ m L - m M ∧ m L - m M ≤ 622/1000*(M-L) := by
  obtain ⟨X, hX⟩ := load_exists τ L hτ hL
  obtain ⟨Y, hY⟩ := load_exists τ M hτ (hL.trans lt.le)
  obtain ⟨left, u, hu, eu⟩ := hm L ⟨hL, lt.le.trans hM⟩ X hX
  obtain ⟨right, v, hv, ev⟩ := hm M ⟨hL.trans lt.le, hM⟩ Y hY
  have cmp := order L M hL lt hM X Y hX hY
  constructor
  · have step := mul_le_mul_of_nonneg_right (window_floor hu) (sub_nonneg.mpr lt.le)
    exact (step.trans (cmp u ⟨by linarith [hu.1], hu.2⟩).1).trans
      (sub_le_sub eu.le (right u hu))
  · exact (sub_le_sub (left v hv) ev.le).trans (cmp v ⟨by linarith [hv.1], hv.2⟩).2

/-- Quantitative comparison of minima, including continuity in capacity.
For the lower estimate evaluate both paths at a minimizing time for the
lighter load. For the upper estimate use a minimizing time for the heavier load. -/
theorem response_minimum {τ : ℝ} (hτ : τ ∈ Icc (14 : ℝ) 87) (order : EarlyOrder τ) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 (36/100)) ∧
      (∀ L ∈ Icc (0 : ℝ) (36/100), WindowMinimum τ L (m L)) ∧
      (∀ L M, 0 ≤ L → L < M → M ≤ 36/100 →
        162/10000*(M-L) ≤ m L - m M ∧ m L - m M ≤ 622/1000*(M-L)) := by
  have exists_min (L : ℝ) : ∃ v, L ∈ Icc (0 : ℝ) (36/100) → WindowMinimum τ L v := by
    by_cases inside : L ∈ Icc (0 : ℝ) (36/100)
    · obtain ⟨v, hv⟩ := minimum_exists hτ inside.1
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => False.elim (inside h)⟩
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice exists_min
  have change := minimum_change hτ order hm
  refine ⟨m, ?_, hm, change⟩
  have bound (L M : ℝ) (hL : 0 ≤ L) (lt : L < M) (hM : M ≤ 36/100) :
      dist (m L) (m M) ≤ 622/1000 * dist L M := by
    obtain ⟨h₁, h₂⟩ := change L M hL lt hM
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ m L - m M),
      abs_of_nonpos (sub_nonpos.mpr lt.le), neg_sub]
    exact h₂
  apply LipschitzOnWith.continuousOn (K := ⟨622/1000, by norm_num⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro L hL M hM
  change dist (m L) (m M) ≤ 622/1000 * dist L M
  rcases lt_trichotomy L M with lt | eq | gt
  · exact bound L M hL.1 lt hM.2
  · simp [eq]
  · rw [dist_comm, dist_comm L M]
    exact bound M L hM.1 gt hL.2

/-- Split the horizon at the window boundaries. At contact the strict
outside estimates exclude both endpoints as possible minimizing times. -/
private theorem window_classify {τ L m : ℝ} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (small : SmallWindow τ) (hL : L ∈ Icc (0 : ℝ) (36/100))
    (hm : WindowMinimum τ L m) {X : ℝ → State} (hX : LoadBounds τ L X) :
    (9/5 < m → ∀ t ∈ Icc τ 100, X t 1 ∈ Ioo (9/5 : ℝ) (11/5)) ∧
    (m = 9/5 → (∀ t ∈ Icc τ 100, X t 1 ∈ Icc (9/5 : ℝ) (11/5)) ∧
      ∃ t ∈ Ioo (τ+1/4) (τ+9/10), X t 1 = 9/5) ∧
    (m < 9/5 → ∃ t ∈ Icc τ (τ+9/10), X t 1 < 9/5) := by
  obtain ⟨upper, early, late⟩ := small L hL X hX
  obtain ⟨lower, s, hs, attained⟩ := hm X hX
  have span (t : ℝ) (ht : t ∈ Icc τ 100) : X t 1 < 11/5 ∧ (9/5 < X t 1 ∨ m ≤ X t 1) := by
    rcases le_total t (τ+9/10) with inTime | after
    · have h : t-τ ∈ Icc (0 : ℝ) (9/10) := ⟨sub_nonneg.mpr ht.1, by linarith⟩
      rw [show t = τ + (t - τ) by ring]
      refine ⟨upper _ h, ?_⟩
      rcases le_total (t-τ) (1/4) with e | w
      · exact Or.inl (early _ ⟨h.1, e⟩)
      · exact Or.inr (lower _ ⟨w, h.2⟩)
    · have result := late t ⟨after, ht.2⟩
      exact ⟨result.2, Or.inl result.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro high t ht
    obtain ⟨top, low⟩ := span t ht
    exact ⟨low.elim id (fun e => high.trans_le e), top⟩
  · intro atEdge
    have eq := attained.trans atEdge
    constructor
    · intro t ht
      obtain ⟨top, low⟩ := span t ht
      exact ⟨low.elim (fun h => h.le) (fun h => atEdge ▸ h), top.le⟩
    · refine ⟨τ+s, ⟨?_, ?_⟩, eq⟩
      · apply lt_of_not_ge
        intro tooSoon
        exact (early s ⟨by linarith [hs.1], by linarith⟩).ne eq.symm
      · apply lt_of_not_ge
        intro tooLate
        exact (late (τ+s) ⟨tooLate, by linarith [hτ.2, hs.2]⟩).1.ne eq.symm
  · intro low
    exact ⟨τ+s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, attained.trans_lt low⟩

/-- Two different critical capacities cannot both describe the same family.
At the smaller one a path must both touch the edge and stay strictly above it. -/
private theorem critical_le {τ c d : ℝ} (hτ : τ ∈ Icc (14 : ℝ) 87) (hd : 0 ≤ d)
    (a : CriticalCapacity τ c) (b : CriticalCapacity τ d) : c ≤ d := by
  by_contra! h
  obtain ⟨X, hX⟩ := load_exists τ d hτ hd
  obtain ⟨t, ht, eq⟩ := ((b d hd X hX).2.1 rfl).2
  exact ((a d hd X hX).1 h t ⟨by linarith [ht.1], by linarith [ht.2, hτ.2]⟩).1.ne eq.symm

/-- The two loads on opposite sides isolate exactly one transition for this
switch time. The order estimate is used only up to capacity 0.36. -/
theorem unique_threshold {τ lo hi : ℝ} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hlo : 0 < lo) (hgap : lo < hi) (hhi : hi ≤ 36/100)
    (order : EarlyOrder τ)
    (safe : ∀ X, LoadBounds τ lo X → ∀ s ∈ Icc (0 : ℝ) (9/10), 9/5 < X (τ+s) 1)
    (fails : ∀ X, LoadBounds τ hi X → ∃ s ∈ Icc (0 : ℝ) (9/10), X (τ+s) 1 < 9/5)
    (small : SmallWindow τ)
    (large : ∀ L : ℝ, 36/100 ≤ L → ∀ X, LoadBounds τ L X →
      ∃ t ∈ Icc τ (τ+56/100), X t 1 < 9/5) :
    ∃! c, c ∈ Ioo lo hi ∧ CriticalCapacity τ c := by
  obtain ⟨m, continuous, minimum, change⟩ := response_minimum hτ order
  have left : 9/5 < m lo := by
    obtain ⟨X, hX⟩ := load_exists τ lo hτ hlo.le
    obtain ⟨s, hs, eq⟩ := (minimum lo ⟨hlo.le, hgap.le.trans hhi⟩ X hX).2
    exact (safe X hX s ⟨by linarith [hs.1], hs.2⟩).trans_eq eq
  have right : m hi < 9/5 := by
    have hh : hi ∈ Icc (0 : ℝ) (36/100) := ⟨(hlo.trans hgap).le, hhi⟩
    obtain ⟨X, hX⟩ := load_exists τ hi hτ hh.1
    obtain ⟨s, hs, below⟩ := fails X hX
    have inside : 1/4 ≤ s := le_of_not_gt fun h =>
      ((small hi hh X hX).2.1 s ⟨hs.1, h.le⟩).asymm below
    exact ((minimum hi hh X hX).1 s ⟨inside, hs.2⟩).trans_lt below
  obtain ⟨c, hc, eq⟩ := intermediate_value_Ioo' hgap.le
    (continuous.mono (Icc_subset_Icc hlo.le hhi)) ⟨right, left⟩
  have lower := (hlo.trans hc.1).le
  have upper := hc.2.le.trans hhi
  have critical : CriticalCapacity τ c := by
    intro L hL X hX
    rcases le_total L (36/100) with light | heavy
    · have inside : L ∈ Icc (0 : ℝ) (36/100) := ⟨hL, light⟩
      obtain ⟨high, edge, low⟩ := window_classify hτ small inside (minimum L inside) hX
      refine ⟨fun lt => high ?_, fun e => edge (e.symm ▸ eq), fun gt => low ?_⟩
      · linarith [(change L c hL lt upper).1]
      · linarith [(change c L lower gt light).1]
    · have lt : c < L := hc.2.trans_le (hhi.trans heavy)
      refine ⟨fun h => False.elim (lt.asymm h), fun e => False.elim (lt.ne e.symm), ?_⟩
      intro _
      obtain ⟨t, ht, low⟩ := large L heavy X hX
      exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, low⟩
  refine ⟨c, ⟨hc, critical⟩, ?_⟩
  rintro d ⟨hd, other⟩
  exact le_antisymm (critical_le hτ lower other critical)
    (critical_le hτ (hlo.trans hd.1).le critical other)

end SAIF
