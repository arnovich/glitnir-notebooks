import SilentMove.Blend
import SilentMove.Optimal

/-! # The entire range of the first remaining squared amplitude

The first deadline gives one possible amplitude. Until the second
deadline, the lower endpoint decreases. After the second deadline
even zero is possible. The upper endpoint never changes. -/
noncomputable section
namespace SilentMove
open Real MeasureTheory Set CircleGate

variable {n : ℕ} {a A D T : ℝ}

theorem top_possible (hn : 0 < n) (hl : 0 < D) (hr : D < turn)
    (ht : turn - (turn-D)/n ≤ T) : (2*sin (D/2))^2 ∈ residuals n D T := by
  obtain ⟨hu,hq,hd⟩ := attainment hn hl.le hr.le
  exact ⟨_,hu.widen ht,hq,hd,next_mode hn hl hr hu hq hd⟩

theorem range_first (hn : 0 < n) (hl : 0 < D) (hr : D < turn) :
    residuals n D (turn - (turn-D)/n) = {(2*sin (D/2))^2} := by
  apply Subset.antisymm
  · rintro z ⟨u,hu,hq,hd,rfl⟩
    exact next_mode hn hl hr hu hq hd
  exact singleton_subset_iff.mpr (top_possible hn hl hr le_rfl)

theorem range_gap (h : Gap n A a) :
    residuals n (turn-2*A) (duration a) =
      Icc ((2*ratio n A a*sin A)^2) ((2*sin A)^2) := by
  have hl : 0 < turn-2*A := by unfold turn; linarith [h.small]
  have hr : turn-2*A < turn := by linarith [h.large]
  have he : sin ((turn-2*A)/2) = sin A := by
    rw [show (turn-2*A)/2 = π-A by unfold turn; ring,sin_pi_sub]
  apply Subset.antisymm
  · rintro z ⟨u,hu,hq,hd,rfl⟩
    have hupp := largest h.pos hu hd hl.le hr.le
    rw [he] at hupp
    refine ⟨?_,hupp⟩
    have hm := signed_optimum h hu hq hd
    have hp := h.parameter.1.1
    have hsin := sin_pos_of_pos_of_lt_pi h.large h.small
    have hw := pow_le_pow_left₀ (show 0 ≤ 2*ratio n A a*sin A by positivity)
      (show 2*ratio n A a*sin A ≤ -C u n by linarith) 2
    rw [neg_sq] at hw
    exact hw.trans (le_add_of_nonneg_right (sq_nonneg _))
  apply interval_filled
  · refine ⟨_,fits h,best_quiet h,best_distance h,?_⟩
    have hs : S (best n A a) n = 0 := sine_zero h.pos h.abs_lt A _
    rw [residual,hs,best_C h h.pos le_rfl]
    simp
    ring
  · have ht : turn-(turn-(turn-2*A))/n ≤ duration a := by
      rw [duration,sub_le_sub_iff_left,le_div_iff₀ (by exact_mod_cast h.pos : 0 < (n:ℝ))]
      linarith [h.left]
    rw [← he]
    exact top_possible h.pos hl hr ht

theorem range_late (hn : 0 < n) (hl : 0 < D) (hr : D < turn)
    (ht : turn - (turn-D)/(↑(n+1:ℕ):ℝ) ≤ T) :
    residuals n D T = Icc 0 ((2*sin (D/2))^2) := by
  apply Subset.antisymm
  · rintro z ⟨u,hu,hq,hd,rfl⟩
    exact ⟨by unfold residual; positivity, largest hn hu hd hl.le hr.le⟩
  apply interval_filled
  · obtain ⟨hu,hq,hd⟩ := attainment (Nat.succ_pos n) hl.le hr.le
    refine ⟨_,hu.widen ht,fun j hj hjn => hq j hj (by omega),hd,?_⟩
    obtain ⟨hx,hy⟩ := (quiet_iff hu.integrable).mp hq n hn (Nat.lt_succ_self _)
    simp [residual,hx,hy]
  · apply top_possible hn hl hr
    refine le_trans (sub_le_sub_left ?_ _) ht
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hr.le) (by positivity)
      (by exact_mod_cast Nat.le_succ n)

end SilentMove
