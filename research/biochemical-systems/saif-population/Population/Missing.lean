import Population.Reflection

/-! # One fewer moment can leave almost any tracking fraction unresolved -/

namespace Population
open Set
noncomputable section

variable {l c T k : ℝ}

private theorem off_level (w : Crossing l c T) (kn : 0 ≤ k) {x : ℝ}
    (small : |x| ∈ Ioc (0 : ℝ) (cost k (7/200)/2)) :
    ∃ a ∈ sides l c T, score k c T a = x := by
  obtain ⟨a, ha, eq⟩ := w.score_span kn (x := x)
    (by linarith only [small.1,small.2])
  have gap : |free T a-9/5| < 7/200 := by
    by_contra! h
    have low := cost_mono kn (by norm_num : (0 : ℝ) ≤ 7/200) h
    have high := (w.score_distance kn ha).1
    rw [eq] at high
    linarith only [small.1, small.2, low, high]
  have la := ha.1.lt_of_ne (by
    intro same
    rw [← same] at gap
    linarith only [(abs_lt.mp gap).1, w.first])
  have at' := ha.2.lt_of_ne (by
    intro same
    rw [same] at gap
    linarith only [(abs_lt.mp gap).2,w.last.1])
  have ne : a ≠ c := by
    intro hit
    rw [hit, Crossing.score_zero] at eq
    exact (abs_pos.mp small.1) eq.symm
  exact ⟨a, (lt_or_gt_of_ne ne).elim (fun h => Or.inl ⟨la,h⟩) (fun h => Or.inr ⟨h,at'⟩), eq⟩

/-- K = n+1 possible support slots, without advance knowledge of
their locations. Even through degree 2K−2 all raw reporter moments
can agree, while the actual tracking fractions are almost disjoint. -/
theorem missing_moment (w : Crossing l c T) (kn : 0 ≤ k) (n : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ p q : Mix, p.Supported (sides l c T) ∧ q.Supported (sides l c T) ∧
      p.size = n+1 ∧ q.size = n+1 ∧ Powers p q (report (1+k) T) (2*n) ∧
      1-ε < q.mean (tracking T) - p.mean (tracking T) := by
  have pos : 0 < cost k (7/200)/2 := by unfold cost; positivity
  obtain ⟨u⟩ := OddMoments.points_exist n pos ep
  choose a ha left using fun i => off_level w kn (x := -u.z i)
    (by rw [abs_neg]; exact u.away i)
  choose b hb right using fun i => off_level w kn (u.away i)
  let p : Mix := ⟨n+1,a,u.w,u.pos,u.unit⟩
  let q : Mix := ⟨n+1,b,u.w,u.pos,u.unit⟩
  refine ⟨p,q,ha,hb,rfl,rfl,?_,?_⟩
  · have same : Powers p q (score k c T) (2*n) := by
      intro j hj
      change ∑ i, u.w i * (score k c T (a i))^j =
        ∑ i, u.w i * (score k c T (b i))^j
      simp only [left, right]
      exact (u.reflected j hj).symm
    have raw := same.reflect (report (1+k) T c)
    simpa only [score, sub_sub_cancel] using raw
  have f0 : tracking T (b 0) = 1 := by
    have mem := (w.label (hb 0)).2.2.2
    rw [w.score_label kn (Ioo_subset_Icc_self mem), right]
    simp [u.side.le]
  have g0 : tracking T (a 0) = 0 := by
    have mem := (w.label (ha 0)).2.2.2
    rw [w.score_label kn (Ioo_subset_Icc_self mem), left]
    simp [u.side.not_ge]
  exact u.difference (fun i => tracking T (b i)) (fun i => tracking T (a i))
    (fun i => by rw [(w.label (hb i)).1]; exact (above_range _ _).1)
    (fun i => by rw [(w.label (ha i)).1]; exact (above_range _ _).2) f0 g0

end
end Population
