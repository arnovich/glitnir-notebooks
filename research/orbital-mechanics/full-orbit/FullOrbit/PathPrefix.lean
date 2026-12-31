import FullOrbit.PathFamily

/-! The angle at a physical switch only uses the loss up to that
switch. This makes the successive prefix maps injective. -/

noncomputable section
namespace FullOrbit
open Set Real OrbitLoss Wind

variable {T F t : ℝ} {z w : S}

lemma Interior.before_fourth (h : Interior T F z) (hf : 0 < F) (ht : t ≤ z.2.2.2) :
    pulse F (mass F z) (choice F z) t =
      max 0 (max (min (F*(z.2.1-z.1)) (F*(t-z.1))) (F*(t-z.1)-F*(z.2.2.1-z.2.1))) := by
  rw [pulse_pos hf (h.parameters hf),bursts]
  have hl := mul_le_mul_of_nonneg_left ht hf.le
  dsimp only [mass,choice]
  rw [min_eq_right (show F*(t-z.1)-F*(z.2.2.1-z.2.1) ≤
    F*(z.2.1-z.1+(z.2.2.2-z.2.2.1)) by linarith)]

lemma Interior.before_third (h : Interior T F z) (hf : 0 < F) (ht : t ≤ z.2.2.1) :
    pulse F (mass F z) (choice F z) t = max 0 (min (F*(z.2.1-z.1)) (F*(t-z.1))) := by
  rw [h.before_fourth hf (ht.trans h.second.le)]
  have hl := mul_le_mul_of_nonneg_left ht hf.le
  have hh := mul_le_mul_of_nonneg_left h.gap.le hf.le
  rw [max_eq_left (le_min (by linarith : F*(t-z.1)-F*(z.2.2.1-z.2.1) ≤ F*(z.2.1-z.1))
    (by linarith : F*(t-z.1)-F*(z.2.2.1-z.2.1) ≤ F*(t-z.1)))]

lemma Interior.before_second (h : Interior T F z) (hf : 0 < F) (ht : t ≤ z.2.1) :
    pulse F (mass F z) (choice F z) t = max 0 (F*(t-z.1)) := by
  rw [h.before_third hf (ht.trans h.gap.le),
    min_eq_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) hf.le)]

lemma Interior.before_first (h : Interior T F z) (hf : 0 < F) (ht : t ≤ z.1) :
    pulse F (mass F z) (choice F z) t = 0 :=
  HalfOrbit.wait (h.parameters hf) ht

lemma Interior.a (h : Interior T F z) : z.1 ∈ Icc 0 T :=
  ⟨h.start.le,(h.first.trans (h.gap.trans (h.second.trans h.finish))).le⟩

lemma Interior.b (h : Interior T F z) : z.2.1 ∈ Icc 0 T :=
  ⟨(h.start.trans h.first).le,(h.gap.trans (h.second.trans h.finish)).le⟩

lemma Interior.c (h : Interior T F z) : z.2.2.1 ∈ Icc 0 T :=
  ⟨h.b.1.trans h.gap.le,(h.second.trans h.finish).le⟩

lemma Interior.d (h : Interior T F z) : z.2.2.2 ∈ Icc 0 T :=
  ⟨h.c.1.trans h.second.le,h.finish.le⟩

namespace Chart

variable (B : Family F)

lemma Family.strict (hz : z ∈ domain F) : StrictMonoOn (B.angle z) (Icc 0 (2*π)) := by
  have n := B.run z hz
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => (B.radius z t)⁻¹ ^ 2)
    (convex_Icc 0 _) n.turn.cont
  · rw [interior_Icc]
    exact fun _ ht => (n.turn.speed _ ht).hasDerivWithinAt
  rw [interior_Icc]
  exact fun _ ht => pow_pos (inv_pos.mpr (n.positive _ (Ioo_subset_Icc_self ht))) _

private lemma Family.at_cut (hz : z ∈ domain F) (hw : w ∈ domain F)
    {s u : ℝ} (hs : s ∈ Icc 0 (2*π)) (hu : u ∈ Icc 0 (2*π))
    (eq : B.angle z s = B.angle w u)
    (same : ∀ t, t ≤ s → t ≤ u →
      pulse F (mass F z) (choice F z) t = pulse F (mass F w) (choice F w) t) :
    s = u := by
  have h : min s u ∈ Icc 0 (2*π) := ⟨le_min hs.1 hu.1,(min_le_left _ _).trans hs.2⟩
  have n := (B.run z hz).restrict h.2
  have m := (B.run w hw).restrict h.2
  have m' : Newton (min s u) (B.angle w) (pulse F (mass F z) (choice F z))
      (B.radius w) (B.speed w) := by
    refine {m with dp := ?_}
    intro t ht
    rw [same _ (ht.2.le.trans (min_le_left _ _)) (ht.2.le.trans (min_le_right _ _))]
    exact m.dp t ht
  have e := (LongWind.unique h.1 ((Interior.law hz B.rate).restrict h) n m').1
    (right_mem_Icc.mpr h.1)
  rcases le_total s u with l|l
  · rw [min_eq_left l] at e
    exact (B.strict hw).injOn hs hu (e.symm.trans eq)
  rw [min_eq_right l] at e
  exact (B.strict hz).injOn hs hu (eq.trans e.symm)

def Family.angles (z : S) : S := cuts (B.angle z) z

lemma Family.angles_cont : ContinuousOn B.angles (domain F) := by
  have hc := B.cont.fst
  exact (hc.comp (continuousOn_id.prodMk continuousOn_id.fst) (fun _ h => ⟨h,Interior.a h⟩)).prodMk
    ((hc.comp (continuousOn_id.prodMk continuousOn_id.snd.fst) (fun _ h => ⟨h,Interior.b h⟩)).prodMk
      ((hc.comp (continuousOn_id.prodMk continuousOn_id.snd.snd.fst)
        (fun _ h => ⟨h,Interior.c h⟩)).prodMk
        (hc.comp (continuousOn_id.prodMk continuousOn_id.snd.snd.snd)
          (fun _ h => ⟨h,Interior.d h⟩))))

theorem Family.angles_inj : PrefixInjective (domain F) B.angles := by
  have a {z w : S} (hz : z ∈ domain F) (hw : w ∈ domain F)
      (e : (B.angles z).1 = (B.angles w).1) : z.1 = w.1 :=
    B.at_cut hz hw (Interior.a hz) (Interior.a hw) e fun _ l r =>
      (Interior.before_first hz B.rate l).trans (Interior.before_first hw B.rate r).symm
  have b {z w : S} (hz : z ∈ domain F) (hw : w ∈ domain F) (ea : z.1 = w.1)
      (e : (B.angles z).2.1 = (B.angles w).2.1) : z.2.1 = w.2.1 := by
    refine B.at_cut hz hw (Interior.b hz) (Interior.b hw) e ?_
    intro t l r
    rw [Interior.before_second hz B.rate l,Interior.before_second hw B.rate r,ea]
  have c {z w : S} (hz : z ∈ domain F) (hw : w ∈ domain F) (ea : z.1 = w.1)
      (eb : z.2.1 = w.2.1) (e : (B.angles z).2.2.1 = (B.angles w).2.2.1) :
      z.2.2.1 = w.2.2.1 := by
    refine B.at_cut hz hw (Interior.c hz) (Interior.c hw) e ?_
    intro t l r
    rw [Interior.before_third hz B.rate l,Interior.before_third hw B.rate r,ea,eb]
  refine ⟨?_,?_,?_,?_⟩ <;> intro z hz w hw e <;> dsimp only [angles,cuts] at e <;>
    have ea := a hz hw (Prod.mk.inj e).1
  · exact Prod.ext ea (Prod.mk.inj e).2
  all_goals have eb := b hz hw ea (Prod.mk.inj (Prod.mk.inj e).2).1
  · exact Prod.ext ea (Prod.ext eb (Prod.mk.inj (Prod.mk.inj e).2).2)
  all_goals have ec := c hz hw ea eb (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).1
  · exact Prod.ext ea (Prod.ext eb (Prod.ext ec (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2))
  refine Prod.ext ea (Prod.ext eb (Prod.ext ec ?_))
  refine B.at_cut hz hw (Interior.d hz) (Interior.d hw) (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2 ?_
  intro t l r
  rw [Interior.before_fourth hz B.rate l,Interior.before_fourth hw B.rate r,ea,eb,ec]

end Chart
end FullOrbit
