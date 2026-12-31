import Pair.Family

/-! # Two monotonicity tests for the finite shot

The first controls the distance to the value K. The second keeps the
trajectory on the correct side of K when it returns to the chosen r. -/
namespace Chain.Shoot
open Set
noncomputable section

variable {K T r h v : ℝ} {w : ℝ → Point}

namespace Shot

private theorem rates (q : Shot K T r h v w) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ i, HasDerivWithinAt (fun t => w t i) (field K (w t) i) (Icc 0 T) t := by
  have sub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (neg_nonpos.mpr (ht.1.trans ht.2)) le_rfl
  exact hasDerivWithinAt_pi.mp ((q.orbit t (sub ht)).mono sub)

theorem d_mono (q : Shot K T r h v w) : MonotoneOn (fun t => w t 1) (Icc 0 T) := by
  refine increasing (d := fun t => (w t 2)^2+(w t 3)^2)
    (fun t ht => q.rates t ht 1) (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem d_nonneg (q : Shot K T r h v w) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ w t 1 := by
  have H := q.d_mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simpa [q.center,seed] using H

theorem travel (q : Shot K T r h v w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t 0 - v ≤ w t 1 := by
  have H : MonotoneOn (fun t => w t 1 - w t 0) (Icc 0 T) := by
    refine increasing (d := fun t => (w t 2-w t 3)^2) ?_ (fun _ _ => sq_nonneg _)
    intro t ht
    refine ((q.rates t ht 1).sub (q.rates t ht 0)).congr_deriv ?_
    simp [field]
    ring
  have h := H (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp [q.center,seed] at h
  linarith only [h]

theorem inward (q : Shot K T r h v w) :
    AntitoneOn (fun t => (K-w t 0)^2+2*(w t 3)^2) (Icc 0 T) := by
  refine decreasing (d := fun t => -(4*w t 1*(w t 3)^2)) ?_
    (fun _ ht => neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) (q.d_nonneg ht))
      (sq_nonneg _)))
  intro t ht
  have H := q.rates t ht
  refine ((((H 0).const_sub K).pow 2).add (((H 3).pow 2).const_mul 2)).congr_deriv ?_
  simp [field]
  ring

theorem right_of_seed (q : Shot K T r h v w) (hv : v ≤ K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    v ≤ w t 0 := by
  have H := q.inward (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp [q.center,seed] at H
  nlinarith only [H,hv,sq_nonneg (w t 3)]

theorem barrier (q : Shot K T r h v w) (hk : 0 < K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t 2*w t 3 ≤ w t 1*(K-w t 0) := by
  have H : MonotoneOn (fun t => w t 1*(K-w t 0)-w t 2*w t 3) (Icc 0 T) := by
    refine increasing (d := fun t => 2*K*(w t 3)^2) ?_ (fun _ _ => by positivity)
    intro t ht
    have H := q.rates t ht
    refine (((H 1).mul ((H 0).const_sub K)).sub ((H 2).mul (H 3))).congr_deriv ?_
    simp [field]
    ring
  have h := H (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simpa [q.center,seed] using h

/-- At an interior maximum above K, the derivative of R would vanish while
the barrier would force it to be strictly negative. -/
theorem stays_below (q : Shot K T r h v w) (hk : 0 < K) (hr : r < K)
    (hv : v ≤ r) (hit : w T 0 = r) {t : ℝ} (ht : t ∈ Icc 0 T) : w t 0 ≤ K := by
  have hc : ContinuousOn (fun t => w t 0) (Icc 0 T) :=
    fun t ht => (q.rates t ht 0).continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hc
  by_contra! h
  have high : K < w s 0 := h.trans_le (hm ht)
  have hlo : 0 < s := lt_of_le_of_ne hs.1 (by
    intro he
    rw [← he,q.center] at high
    exact (hv.trans hr.le).not_gt high)
  have hhi : s < T := lt_of_le_of_ne hs.2 (by
    intro he
    rw [he,hit] at high
    exact hr.not_ge high.le)
  have near := Icc_mem_nhds hlo hhi
  have dh := (hm.isLocalMax near).hasDerivAt_eq_zero ((q.rates s hs 0).hasDerivAt near)
  change 2*w s 2*w s 3 = 0 at dh
  have hd : 0 < w s 1 := by linarith only [q.travel hs,hv,hr,high]
  have neg := mul_neg_of_pos_of_neg hd (sub_neg.mpr high)
  linarith only [neg,q.barrier hk hs,dh]

end Shot
end
end Chain.Shoot
