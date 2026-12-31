import LongWind.Clock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Losing three fifths by two bursts at the ends of half an orbit

The unit of time makes the initial period 2π. Both winds have unit rate
during a total of 3/5 time units, with the same intervening coast.
-/

noncomputable section
namespace Reversal
open Set Real OrbitLoss

/-- Lose a first, coast, then spend the remaining 3/5 − a by time π. -/
def wind (a t : ℝ) := max (min a t) (t - (π - 3/5))

/-- End of the coast. -/
def resumeAt (a : ℝ) := π - (3/5 - a)

variable {a t : ℝ} {θ r p : ℝ → ℝ}

lemma times (ha : a ∈ Icc (0:ℝ) (3/5)) :
    0 ≤ a ∧ a ≤ resumeAt a ∧ resumeAt a ≤ π := by
  unfold resumeAt
  exact ⟨ha.1,by linarith [pi_gt_d2],by linarith [ha.2]⟩

/-- The physical increment cap, exact final fraction lost, and three
successive legs, including their common endpoints. -/
theorem schedule (ha : a ∈ Icc (0:ℝ) (3/5)) :
    Capped π 1 id (wind a) ∧ wind a π = 3/5 ∧
    (∀ t ∈ Icc 0 a, wind a t = t) ∧
    (∀ t ∈ Icc a (resumeAt a), wind a t = a) ∧
    (∀ t ∈ Icc (resumeAt a) π, wind a t = t - (π - 3/5)) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [wind,min_eq_right ha.1,max_eq_left (by linarith [pi_gt_d2])]
  · intro s t _ h _
    refine ⟨sub_nonneg.mpr (max_le_max (min_le_min le_rfl h) (sub_le_sub_right h _)),?_⟩
    rw [sub_le_iff_le_add,id_eq,id_eq,one_mul,add_comm (t-s),wind,wind,
      ← max_add_add_right,← min_add_add_right]
    exact max_le_max (min_le_min (by linarith) (by linarith)) (by linarith)
  · rw [wind,max_eq_right (min_le_of_left_le (by linarith [ha.2]))]
    ring
  · intro t ht
    rw [wind,min_eq_right ht.2,max_eq_left (by linarith [pi_gt_d2])]
  · intro t ht
    have hu := ht.2
    unfold resumeAt at hu
    rw [wind,min_eq_left ht.1,max_eq_left (by linarith)]
  · intro t ht
    have hl := ht.1
    unfold resumeAt at hl
    exact max_eq_right (min_le_of_left_le (by linarith))

lemma law (ha : a ∈ Icc (0:ℝ) (3/5)) : LongWind.Law π (wind a) :=
  LongWind.of_cap zero_le_one (schedule ha).1 ((schedule ha).2.1.trans_le (by norm_num))

lemma first_rate (ha : a ∈ Icc (0:ℝ) (3/5)) (ht : t ∈ Ioo 0 a) :
    HasDerivAt (wind a) 1 t :=
  (hasDerivAt_id' t).congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs => (schedule ha).2.2.1 s (Ioo_subset_Icc_self hs))

lemma coast_rate (ha : a ∈ Icc (0:ℝ) (3/5)) (ht : t ∈ Ioo a (resumeAt a)) :
    HasDerivAt (wind a) 0 t :=
  (hasDerivAt_const t a).congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs => (schedule ha).2.2.2.1 s (Ioo_subset_Icc_self hs))

lemma last_rate (ha : a ∈ Icc (0:ℝ) (3/5)) (ht : t ∈ Ioo (resumeAt a) π) :
    HasDerivAt (wind a) 1 t :=
  ((hasDerivAt_id' t).sub_const (π - 3/5)).congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs => (schedule ha).2.2.2.2 s (Ioo_subset_Icc_self hs))

lemma strip (n : Newton π θ (wind a) r p) (ha : a ∈ Icc (0:ℝ) (3/5))
    (ht : t ∈ Icc 0 π) : (r t)⁻¹ ≤ 1 ∧ |p t| ≤ wind a t := by
  obtain ⟨_,h,hp⟩ := LongWind.strip (n.motion.restrict ht.2) (n.turn.restrict ht.2)
    ((law ha).restrict ht) ht.1
  exact ⟨sub_nonpos.mp h,hp⟩

lemma slow (n : Newton π θ (wind a) r p) (ha : a ∈ Icc (0:ℝ) (3/5))
    (ht : t ∈ Icc 0 π) : θ t ≤ t := by
  have hu (s : ℝ) (hs : s ∈ Ioo 0 π) : 0 ≤ 1 - (r s)⁻¹ ^ 2 := by
    have he := Ioo_subset_Icc_self hs
    nlinarith [(strip n ha he).1, inv_pos.mpr (n.positive _ he)]
  have hh := rising (g := fun s => 1 - (r s)⁻¹ ^ 2) (continuousOn_id.sub n.turn.cont)
    (fun s hs => (hasDerivAt_id s).sub (n.turn.speed s hs)) hu
    (left_mem_Icc.mpr pi_pos.le) ht ht.1
  simpa [n.turn.start] using hh

end Reversal
