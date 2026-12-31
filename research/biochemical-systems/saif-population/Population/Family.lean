import Population.Crossing

/-! # One query time for all the comparisons

The lower edge of the band is 1.8. The earlier and later endpoint
solutions have free levels at least 0.035 below and above it. The
whole interval in between is attained by varying only the switch time.
-/

namespace Population
open SAIF Sampling Set
noncomputable section

structure Crossing (l c T : ℝ) : Prop extends Window l T where
  positive : 0 < l
  width : T = l+1/20
  first : free T l ≤ 353/200
  last : free T T ∈ Icc (367/200 : ℝ) (11/5)
  left : l < c
  right : c < T
  boundary : free T c = 9/5

theorem crossing_exists : ∃ l c T : ℝ, Crossing l c T := by
  obtain ⟨l, lp, hi, X, Y, hx, hy, x, y, _⟩ :=
    Readout.hidden_step (1/20) (by norm_num)
  let T := l+1/20
  have lt : l < T := by unfold T; linarith
  have w : Window l T := ⟨lp.le, by unfold T; linarith, by unfold T; linarith⟩
  have endpt : T ∈ Icc (0 : ℝ) 100 := w.sub (right_mem_Icc.mpr lt.le)
  have ex := path_eq (w.sub (left_mem_Icc.mpr lt.le)) hx endpt
  have ey := path_eq endpt hy endpt
  have low : free T l ≤ 353/200 := by
    unfold free
    rw [ex]
    change X T 1 ≤ _ at x
    linarith only [x]
  have high : free T T ∈ Icc (367/200 : ℝ) (11/5) := by
    unfold free
    rw [ey]
    exact ⟨by change _ ≤ Y (l+1/20) 1; linarith only [y.1], y.2⟩
  obtain ⟨c, hc, eq⟩ := intermediate_value_Icc lt.le
    (w.continuous (right_mem_Icc.mpr endpt.1)).1
    (show (9/5 : ℝ) ∈ Icc (free T l) (free T T) from
      ⟨by linarith only [low], by linarith only [high.1]⟩)
  have lc := hc.1.lt_of_ne (by intro h; rw [h] at low; linarith only [low, eq])
  have ct := hc.2.lt_of_ne (by intro h; rw [h] at eq; linarith only [high.1, eq])
  exact ⟨l, c, T, w, lp, rfl, low, high, lc, ct, eq⟩

namespace Crossing
variable {l c T t : ℝ} (w : Crossing l c T)
include w

theorem endpt : T ∈ Icc (0 : ℝ) T :=
  right_mem_Icc.mpr (w.start.trans (w.left.trans w.right).le)

theorem cut : c ∈ Icc l T := ⟨w.left.le, w.right.le⟩

theorem attainable {y : ℝ} (level : y ∈ Icc (353/200 : ℝ) (367/200)) :
    ∃ a ∈ Icc l T, free T a = y :=
  intermediate_value_Icc (w.left.trans w.right).le (w.continuous w.endpt).1
    (show y ∈ Icc (free T l) (free T T) from
      ⟨w.first.trans level.1, level.2.trans w.last.1⟩)

theorem cap (ht : t ∈ Icc l T) : free T t ≤ 11/5 :=
  (w.strict.monotoneOn ht (right_mem_Icc.mpr (w.left.trans w.right).le) ht.2).trans w.last.2

theorem label (ht : t ∈ sides l c T) : tracking T t = above c t ∧
    free T t ≠ 9/5 ∧ free T t < 11/5 ∧ t ∈ Ioo l T := by
  have top := right_mem_Icc.mpr (w.left.trans w.right).le
  rcases ht with left | right
  · have all : t ∈ Ioo l T := ⟨left.1, left.2.trans w.right⟩
    have low := w.strict (Ioo_subset_Icc_self all) w.cut left.2
    rw [w.boundary] at low
    have outside : free T t ∉ Icc (9/5 : ℝ) (11/5) := fun h => low.not_ge h.1
    exact ⟨by simp [tracking, inBand, above, outside, left.2.not_gt],
      low.ne, by linarith only [low], all⟩
  have all : t ∈ Ioo l T := ⟨w.left.trans right.1, right.2⟩
  have low := w.strict w.cut (Ioo_subset_Icc_self all) right.1
  rw [w.boundary] at low
  have hi := (w.strict (Ioo_subset_Icc_self all) top right.2).trans_le w.last.2
  have inside : free T t ∈ Icc (9/5 : ℝ) (11/5) := ⟨low.le, hi.le⟩
  exact ⟨by simp [tracking, inBand, above, inside, right.1], low.ne', hi, all⟩

theorem reading_at (β : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ContinuousAt (report β t) c :=
  (w.reading β ht).continuousAt (Icc_mem_nhds w.left w.right)

theorem ambiguity {n : ℕ} (a : Survey n) (regular : a.Regular c) {ε : ℝ} (ep : 0 < ε) :
    ∃ p q : Mix, OnSides l c T n p q ∧ a.answers p.mean = a.answers q.mean ∧
      1-ε < q.mean (tracking T) - p.mean (tracking T) := by
  obtain ⟨p, q, off, same, high⟩ := adaptive w.left w.right a regular ep
  refine ⟨p, q, off, same, ?_⟩
  rwa [q.congr (g := above c) (fun i => (w.label (off.right i)).1),
       p.congr (g := above c) (fun i => (w.label (off.left i)).1)]

theorem fixed_list {n : ℕ} (f : Fin n → Probe) (hf : ∀ i, ContinuousAt (f i) c)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ p q : Mix, OnSides l c T n p q ∧ (∀ i, p.mean (f i) = q.mean (f i)) ∧
      1-ε < q.mean (tracking T) - p.mean (tracking T) := by
  obtain ⟨p, q, off, same, gap⟩ :=
    w.ambiguity (Survey.fixed f) (Survey.fixed_regular _ hf) ep
  rw [Survey.fixed_answers, Survey.fixed_answers] at same
  exact ⟨p, q, off, congrFun same, gap⟩

/-- All reported means and all within-trajectory second products
can agree, including the variances after centering. -/
theorem moments {n : ℕ} (f : Fin n → Probe) (hf : ∀ i, ContinuousAt (f i) c)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ p q : Mix, OnSides l c T (n+n*n) p q ∧
      (∀ i, p.mean (f i) = q.mean (f i)) ∧
      (∀ i j, p.mean (fun t => f i t * f j t) = q.mean (fun t => f i t * f j t)) ∧
      (∀ i, p.variance (f i) = q.variance (f i)) ∧
      1-ε < q.mean (tracking T) - p.mean (tracking T) := by
  let I := Fin n ⊕ Fin n × Fin n
  let e : I ≃ Fin (n+n*n) := Fintype.equivFinOfCardEq (by simp [I])
  let g : I → Probe := Sum.elim f (fun ij t => f ij.1 t * f ij.2 t)
  have cont (i : I) : ContinuousAt (g i) c := by
    rcases i with i | ⟨i,j⟩
    · exact hf i
    · exact (hf i).mul (hf j)
  obtain ⟨p, q, off, same, gap⟩ :=
    w.fixed_list (fun i => g (e.symm i)) (fun _ => cont _) ep
  have all (i : I) : p.mean (g i) = q.mean (g i) := by
    simpa only [e.symm_apply_apply] using same (e i)
  have one (i) : p.mean (f i) = q.mean (f i) := all (.inl i)
  have two (i j) : p.mean (fun t => f i t * f j t) = q.mean (fun t => f i t * f j t) :=
    all (.inr (i,j))
  refine ⟨p, q, off, one, two, ?_, gap⟩
  intro i
  simp only [Mix.variance_eq, sq, one, two]

end Crossing
end
end Population
