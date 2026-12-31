import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SAIF.Model

/-! # A single minimum of the unbound output

It is enough to check the second derivative on the short middle interval
where the first derivative changes sign. The outer intervals need only
the signs of the first derivative.
-/

namespace SAIF
open Set

/-- Second derivative of the unbound output at fixed binding capacity. -/
noncomputable def acceleration (L : ℝ) (p : State) : ℝ :=
  field L p 0 + (1 + p 1) * field L p 4 - ((1 + L) - p 4) * field L p 1

theorem rate_deriv {L a b t : ℝ} {X : ℝ → State} (hs : solves L a b X)
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun v => field L (X v) 1) (acceleration L (X t)) (Icc a b) t := by
  have d := hasDerivWithinAt_pi.mp (hs t ht)
  have eq : acceleration L (X t) = field L (X t) 0 - field L (X t) 1 -
      (field L (X t) 1 * (L - X t 4) + X t 1 * (-field L (X t) 4) - field L (X t) 4) := by
    unfold acceleration
    ring
  rw [eq]
  exact ((d 0).sub (d 1)).sub (((d 1).mul ((d 4).const_sub L)).sub (d 4))

/-- The output falls strictly until its stationary point, then rises strictly. -/
theorem turn {L a b l r s u : ℝ} {X : ℝ → State}
    (hs : solves L a b X) (left : a ≤ l) (right : u ≤ b)
    (ls : l < s) (st : s < r) (ru : r < u)
    (down : ∀ t ∈ Icc l s, field L (X t) 1 < 0)
    (bend : ∀ t ∈ Icc s r, 0 < acceleration L (X t))
    (up : ∀ t ∈ Icc r u, 0 < field L (X t) 1) :
    ∃ c ∈ Ioo s r, field L (X c) 1 = 0 ∧
      StrictAntiOn (fun t => X t 1) (Icc l c) ∧ StrictMonoOn (fun t => X t 1) (Icc c u) := by
  have mid : Icc s r ⊆ Icc a b := Icc_subset_Icc (left.trans ls.le) (ru.le.trans right)
  have d : ∀ t ∈ Icc s r, HasDerivWithinAt (fun v => field L (X v) 1)
      (acceleration L (X t)) (Icc s r) t := fun t ht => (rate_deriv hs (mid ht)).mono mid
  have cont : ContinuousOn (fun t => field L (X t) 1) (Icc s r) :=
    fun t ht => (d t ht).continuousWithinAt
  have inc : StrictMonoOn (fun t => field L (X t) 1) (Icc s r) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => acceleration L (X t)) (convex_Icc s r)
      cont (fun t ht => (d t (interior_subset ht)).mono interior_subset)
      (fun t ht => bend t (interior_subset ht))
  obtain ⟨c, hc, zero⟩ := intermediate_value_Ioo st.le cont
    ⟨down s (right_mem_Icc.mpr ls.le), up r (left_mem_Icc.mpr ru.le)⟩
  have cm := Ioo_subset_Icc_self hc
  have out := fun t ht => hasDerivWithinAt_pi.mp (hs t ht) 1
  refine ⟨c, hc, zero, ?_, ?_⟩
  · have pre : Icc l c ⊆ Icc a b := Icc_subset_Icc left (mid cm).2
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t => field L (X t) 1) (convex_Icc l c)
      (fun t ht => ((out t (pre ht)).mono pre).continuousWithinAt)
      (fun t ht => (out t (pre (interior_subset ht))).mono (interior_subset.trans pre)) ?_
    rw [interior_Icc]
    intro t ht
    rcases le_total t s with h | h
    · exact down t ⟨ht.1.le, h⟩
    · exact (inc ⟨h, ht.2.le.trans cm.2⟩ cm ht.2).trans_eq zero
  · have post : Icc c u ⊆ Icc a b := Icc_subset_Icc (mid cm).1 right
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => field L (X t) 1) (convex_Icc c u)
      (fun t ht => ((out t (post ht)).mono post).continuousWithinAt)
      (fun t ht => (out t (post (interior_subset ht))).mono (interior_subset.trans post)) ?_
    rw [interior_Icc]
    intro t ht
    rcases le_total r t with h | h
    · exact up t ⟨h, ht.2.le⟩
    · exact zero.symm.trans_lt (inc cm ⟨cm.1.trans ht.1.le, h⟩ ht.1)

end SAIF
