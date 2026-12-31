import OrbitLoss.Model

/-! Four switching times give five legs. The rate alternates between
m and n, beginning and ending at m. Degenerate legs are allowed.
The two-pulse family has m=0. Its complement has n=0. -/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

def hinge (a t : ℝ) := max (t-a) 0

def active (a b c d t : ℝ) :=
  hinge a t - hinge b t + (hinge c t - hinge d t)

def program (m n a b c d t : ℝ) :=
  m*(t - active a b c d t) + n*active a b c d t

structure Times (T a b c d : ℝ) : Prop where
  start : 0 ≤ a
  first : a ≤ b
  gap : b ≤ c
  second : c ≤ d
  end_le : d ≤ T

variable {T F a b c d m n s t : ℝ}

lemma hinge_order (hab : a ≤ b) (hst : s ≤ t) :
    hinge b t - hinge b s ≤ hinge a t - hinge a s := by
  unfold hinge
  rcases le_total b s with hb|hb
  · rw [max_eq_left (sub_nonneg.mpr (hb.trans hst)),max_eq_left (sub_nonneg.mpr hb),
      max_eq_left (sub_nonneg.mpr (hab.trans (hb.trans hst))),max_eq_left (sub_nonneg.mpr (hab.trans hb))]
    linarith
  rw [max_eq_right (sub_nonpos.mpr hb),sub_zero]
  refine max_le ?_ (sub_nonneg.mpr (max_le_max (sub_le_sub_right hst a) le_rfl))
  rw [le_sub_iff_add_le,add_comm,← max_add_add_right]
  exact max_le (le_max_of_le_left (by linarith)) (le_max_of_le_left (by linarith))

lemma Times.length (h : Times T a b c d) (hs : 0 ≤ s) (ht : s ≤ t) :
    active a b c d t - active a b c d s ∈ Icc 0 (t-s) := by
  have hh := hinge_order h.start ht
  simp only [hinge,sub_zero,max_eq_left hs,max_eq_left (hs.trans ht)] at hh
  have hh' : hinge a t - hinge a s ≤ t-s := hh
  have hd : hinge d s ≤ hinge d t := max_le_max (sub_le_sub_right ht d) le_rfl
  unfold active
  constructor <;> linarith [hinge_order h.first ht,hinge_order h.gap ht,hinge_order h.second ht]

lemma Times.cap (h : Times T a b c d) (hm : m ∈ Icc 0 F) (hn : n ∈ Icc 0 F) :
    Capped T F id (program m n a b c d) := by
  constructor
  · simp [program,active,hinge,max_eq_right (neg_nonpos.mpr h.start),
      max_eq_right (neg_nonpos.mpr (h.start.trans h.first)),
      max_eq_right (neg_nonpos.mpr (h.start.trans (h.first.trans h.gap))),
      max_eq_right (neg_nonpos.mpr (h.start.trans (h.first.trans (h.gap.trans h.second))))]
  intro s t hs ht _
  obtain ⟨hl,hu⟩ := h.length hs ht
  have hv := sub_nonneg.mpr hu
  simp only [program,id_eq]
  constructor
  · linarith [mul_nonneg hm.1 hv,mul_nonneg hn.1 hl]
  linarith [mul_le_mul_of_nonneg_right hm.2 hv,mul_le_mul_of_nonneg_right hn.2 hl]

lemma Times.finish (h : Times T a b c d) (m n : ℝ) :
    program m n a b c d T = m*(T-(b-a+(d-c))) + n*(b-a+(d-c)) := by
  have hc := h.second.trans h.end_le
  have hb := h.gap.trans hc
  rw [program,active,hinge,hinge,hinge,hinge,max_eq_left (sub_nonneg.mpr (h.first.trans hb)),
    max_eq_left (sub_nonneg.mpr hb),max_eq_left (sub_nonneg.mpr hc),
    max_eq_left (sub_nonneg.mpr h.end_le)]
  ring

lemma before (ht : t < a) : HasDerivAt (hinge a) 0 t := by
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  exact Filter.eventually_of_mem (gt_mem_nhds ht) (fun _ hs => max_eq_right (sub_nonpos.mpr (le_of_lt hs)))

lemma after (ht : a < t) : HasDerivAt (hinge a) 1 t := by
  apply ((hasDerivAt_id' t).sub_const a).congr_of_eventuallyEq
  exact Filter.eventually_of_mem (lt_mem_nhds ht) (fun _ hs => max_eq_left (sub_nonneg.mpr (le_of_lt hs)))

lemma leg {A B C D : ℝ}
    (ha : HasDerivAt (hinge a) A t) (hb : HasDerivAt (hinge b) B t)
    (hc : HasDerivAt (hinge c) C t) (hd : HasDerivAt (hinge d) D t) (m n : ℝ) :
    HasDerivAt (program m n a b c d) (m*(1-(A-B+(C-D)))+n*(A-B+(C-D))) t := by
  have h := (ha.sub hb).add (hc.sub hd)
  exact (((hasDerivAt_id' t).sub h).const_mul m).add (h.const_mul n)

def UniformLeg (q : ℝ → ℝ) (a b m : ℝ) := ∀ t ∈ Ioo a b, HasDerivAt q m t

lemma Times.legs (h : Times T a b c d) (m n : ℝ) :
    UniformLeg (program m n a b c d) 0 a m ∧ UniformLeg (program m n a b c d) a b n ∧
    UniformLeg (program m n a b c d) b c m ∧ UniformLeg (program m n a b c d) c d n ∧
    UniformLeg (program m n a b c d) d T m := by
  have ac := h.first.trans h.gap
  have bd := h.gap.trans h.second
  have ad := h.first.trans bd
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro t ht
  · simpa using leg (before ht.2) (before (ht.2.trans_le h.first))
      (before (ht.2.trans_le ac)) (before (ht.2.trans_le ad)) m n
  · simpa using leg (after ht.1) (before ht.2)
      (before (ht.2.trans_le h.gap)) (before (ht.2.trans_le bd)) m n
  · simpa using leg (after (h.first.trans_lt ht.1)) (after ht.1)
      (before ht.2) (before (ht.2.trans_le h.second)) m n
  · simpa using leg (after (ac.trans_lt ht.1)) (after (h.gap.trans_lt ht.1))
      (after ht.1) (before ht.2) m n
  · simpa using leg (after (ad.trans_lt ht.1)) (after (bd.trans_lt ht.1))
      (after (h.second.trans_lt ht.1)) (after ht.1) m n

end LongWind
