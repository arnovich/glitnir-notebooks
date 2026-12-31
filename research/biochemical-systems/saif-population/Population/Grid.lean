import Population.Signal

/-! # Exact recovery when the candidate times are known

If the switch must occur on a known finite grid, the mean signal at
every grid point after the first determines the probability law.
In contrast, sampling at those times without a support assumption
does not generally suffice.
-/

namespace Population
open SAIF Sampling Set
noncomputable section

/-- Only grid points with a strictly earlier candidate are queried. -/
def Observed (k : ℝ) (s : Finset ℝ) (p q : Mix) : Prop :=
  ∀ t ∈ s, (∃ x ∈ s, x < t) → p.mean (report (1+k) t) = q.mean (report (1+k) t)

variable {l T k a b : ℝ}

theorem early_signal (w : Window l T) (kn : 0 ≤ k)
    (ha : a ∈ Icc l T) (hb : b ∈ Icc l T) (lt : a < b) :
    report (1+k) b b < report (1+k) b a := by
  have r : Window l b := ⟨w.start, hb.2.trans w.stop, by linarith only [hb.2, w.short]⟩
  have x : a ∈ Icc l b := ⟨ha.1,lt.le⟩
  have y := right_mem_Icc.mpr hb.1
  have pos := sub_pos.mpr (r.strict x y lt)
  have costPos : 0 < cost k (free b b-free b a) := by unfold cost; positivity
  exact sub_pos.mp (costPos.trans_le (r.compare x y lt.le kn).1)

theorem later_signal (w : Window l T) (ha : a ∈ Icc l T) (hb : b ∈ Icc l T)
    (lt : a ≤ b) (β : ℝ) : report β a b = report β a a := by
  have eq := (w.pair ha hb lt).sharedStart (right_mem_Icc.mpr (w.sub ha).1)
  simp only [report, free, occupied, eq]

/-- At each induction step, adjust at the earliest candidate using
the reading at the next candidate. After subtraction of its unloaded
value that reading vanishes at all the remaining candidates. -/
private theorem interpolate (w : Window l T) (kn : 0 ≤ k) (p q : Mix) (f : Probe)
    (s : Finset ℝ) (valid : ∀ a ∈ s, a ∈ Icc l T) (obs : Observed k s p q) :
    ∃ g : Probe, (∀ a ∈ s, g a = f a) ∧ p.mean g = q.mean g := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 0, by simp, by rw [p.const, q.const]⟩
  | insert a s least ih =>
    have va := valid a (Finset.mem_insert_self _ _)
    have vs : ∀ b ∈ s, b ∈ Icc l T := fun b h => valid b (Finset.mem_insert_of_mem h)
    rcases s.eq_empty_or_nonempty with empty | nonempty
    · exact ⟨fun _ => f a, by simp [empty], by rw [p.const, q.const]⟩
    have old : Observed k s p q := by
      rintro t ht ⟨u,hu,lt⟩
      exact obs t (Finset.mem_insert_of_mem ht) ⟨u,Finset.mem_insert_of_mem hu,lt⟩
    obtain ⟨g, agree, same⟩ := ih vs old
    let b := s.min' nonempty
    have bs : b ∈ s := s.min'_mem nonempty
    have ab := least b bs
    let H := report (1+k) b
    have signal : p.mean H = q.mean H := obs b (Finset.mem_insert_of_mem bs)
      ⟨a,Finset.mem_insert_self _ _,ab⟩
    have ne : H a - H b ≠ 0 := (sub_pos.mpr (early_signal w kn va (vs _ bs) ab)).ne'
    let r := (f a-g a)/(H a-H b)
    refine ⟨fun x => g x + (r * H x + -(r * H b)), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with eq | xs
      · subst x
        linarith only [show r * (H a-H b) = f a-g a from div_mul_cancel₀ _ ne]
      have zero : H x = H b := later_signal w (vs _ bs) (vs _ xs) (s.min'_le x xs) _
      dsimp only
      rw [zero, agree x xs]
      ring
    rw [p.add g (fun x => r * H x + -(r * H b)), q.add g (fun x => r * H x + -(r * H b)),
      p.affine, q.affine, signal, same]

theorem known_grid (w : Window l T) (kn : 0 ≤ k)
    {s : Finset ℝ} (valid : ∀ a ∈ s, a ∈ Icc l T)
    {p q : Mix} (hp : p.Supported (s : Set ℝ)) (hq : q.Supported (s : Set ℝ))
    (obs : Observed k s p q) (f : Probe) : p.mean f = q.mean f := by
  obtain ⟨g, agree, same⟩ := interpolate w kn p q f s valid obs
  exact (p.congr (f := g) (g := f) fun i => agree _ (hp i)).symm.trans
    (same.trans (q.congr fun i => agree _ (hq i)))

/-- For finite populations with unknown finite supports a complete
exact mean history also suffices. Use the union of the two supports
as the grid in the comparison. -/
theorem whole_mean (w : Window l T) (kn : 0 ≤ k) {p q : Mix}
    (hp : p.Supported (Icc l T)) (hq : q.Supported (Icc l T))
    (obs : ∀ t ∈ Icc l T, p.mean (report (1+k) t) = q.mean (report (1+k) t))
    (f : Probe) : p.mean f = q.mean f := by
  let s := Finset.univ.image p.time ∪ Finset.univ.image q.time
  have valid : ∀ a ∈ s, a ∈ Icc l T := by
    intro a ha
    rcases Finset.mem_union.mp ha with left | right
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp left
      exact hp i
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp right
    exact hq i
  exact known_grid w kn valid
    (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun t ht _ => obs t (valid t ht)) f

end
end Population
