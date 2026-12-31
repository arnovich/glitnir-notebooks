import FullOrbit.Boundary

/-! Equality of the physical rates determines the switches of every
strictly interior schedule in angular coordinates. -/
noncomputable section
namespace FullOrbit
open Set Real MeasureTheory

variable {L F : ℝ} {w u : S} {X Y : Arc L}

private lemma common {a b c d : ℝ} (h : Agrees X Y) (ne : c ≠ d)
    (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ L)
    (p : ∀ s ∈ Ioo a b, rate X s = c) (q : ∀ s ∈ Ioo a b, rate Y s = d) : False := by
  have nn : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ab)).ne'
  obtain ⟨s,hs,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nn (ae_restrict_of_ae h)
  exact ne ((p s hs).symm.trans ((e (Ioo_subset_Ioo lo hi hs)).trans (q s hs)))

private lemma front {a b c d e f g : ℝ} (h : Agrees X Y) (ne : f ≠ g)
    (lo : 0 ≤ a) (ab : a < b) (bc : b < c) (hi : c ≤ L)
    (ad : a < d) (de : d < e) (ei : e ≤ L)
    (p : ∀ s ∈ Ioo a b, rate X s = f) (q : ∀ s ∈ Ioo b c, rate X s = g)
    (r : ∀ s ∈ Ioo a d, rate Y s = f) (v : ∀ s ∈ Ioo d e, rate Y s = g) : b = d := by
  rcases lt_trichotomy b d with l|l|l
  · exact (common h ne.symm (lo.trans ab.le) (lt_min bc l) ((min_le_left _ _).trans hi)
      (fun s hs => q s ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩)
      (fun s hs => r s ⟨ab.trans hs.1,hs.2.trans_le (min_le_right _ _)⟩)).elim
  · exact l
  exact (common h ne (lo.trans ad.le) (lt_min l de) ((min_le_right _ _).trans ei)
    (fun s hs => p s ⟨ad.trans hs.1,hs.2.trans_le (min_le_left _ _)⟩)
    (fun s hs => v s ⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩)).elim

lemma chart_eq (hf : 0 < F) (p : ChartPoint F w X) (q : ChartPoint F u Y)
    (h : Agrees X Y) : w = u := by
  have m := p.schedule hf
  have n := q.schedule hf
  have a := front h hf.ne le_rfl p.start p.first
    (p.gap.trans (p.second.trans p.finish)).le q.start q.first
    (q.gap.trans (q.second.trans q.finish)).le m.off₀ m.on₁ n.off₀ n.on₁
  have b := front h hf.ne' p.start.le p.first p.gap (p.second.trans p.finish).le
    (a.trans_lt q.first) q.gap (q.second.trans q.finish).le
    m.on₁ m.off₁ (by rw [a]; exact n.on₁) n.off₁
  have c := front h hf.ne (p.start.trans p.first).le p.gap p.second p.finish.le
    (b.trans_lt q.gap) q.second q.finish.le
    m.off₁ m.on₂ (by rw [b]; exact n.off₁) n.on₂
  have d := front h hf.ne' ((p.start.trans p.first).trans p.gap).le
    p.second p.finish le_rfl (c.trans_lt q.second) q.finish le_rfl
    m.on₂ m.off₂ (by rw [c]; exact n.on₂) n.off₂
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

end FullOrbit
