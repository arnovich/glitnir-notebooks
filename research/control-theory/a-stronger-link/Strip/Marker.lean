import Tilt.Bracket

/-! # Two-sided control of the marker loss

Combining the derivatives of the penalty and the marker gives bounds
stronger than the absolute estimates used in the one-parameter trial.
Here the initial penalty matters. -/
namespace Chain.Tilt
open Set Filter Topology
noncomputable section

def mark (w : Path) : ℝ := finalD w*(finalR w-2)

namespace Shot
variable {d e t : ℝ} {w : Path} (q : Shot d e w)
include q

theorem mark_limit : Tendsto (fun t => marker (w t)) atTop (𝓝 (mark w)) := by
  simpa [marker,mark] using ((q.d_limit.mul (q.r_limit.sub_const 2)).add
    (q.c_limit.mul q.e_limit))

theorem penalty_limit : Tendsto (fun t => penalty (w t)) atTop (𝓝 ((finalR w-2)^2)) := by
  simpa [penalty] using (((q.r_limit.sub_const 2).pow 2).add ((q.e_limit.pow 2).const_mul 2))

theorem penalty_fine (ht : 0 ≤ t) :
    penalty (w t) ≤ penalty (w 0)+1/50000000 := by
  have H := decreases ht
    (fun r => (q.penalty_rate r).add ((q.marker_rate r).const_mul (1/100000))) (by
      intro r hr
      linear_combination 4*(w r 3)^2 * q.d_pos hr.1 +
        4*(w r 3)^2 * (abs_le.mp q.small).1)
  simp only [Pi.add_apply,q.score] at H
  have hh : e-1/500 ≤ marker (w t) := by
    rcases le_total 1 t with h | h
    · exact (q.loss_bound h).1
    exact (q.loss_bound (le_refl 1)).1.trans (decreases h q.marker_rate
      (fun _ _ => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
  linarith only [H,hh]

theorem mark_lower : e-5*(penalty (w 0)+1/50000000) ≤ mark w := by
  let J := penalty (w 0)+1/50000000
  have early := increases (show (0:ℝ) ≤ 1 by norm_num)
    (fun r => (q.marker_rate r).add ((hasDerivAt_id' r).const_mul (2*J))) (by
      intro r hr
      have H : penalty (w r) ≤ J := q.penalty_fine hr.1
      unfold penalty at H
      linarith only [H,sq_nonneg (w r 0-2)])
  simp only [Pi.add_apply,q.score] at early
  apply ge_of_tendsto q.mark_limit
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have later := increases hx
    (fun r => (q.marker_rate r).sub ((q.penalty_rate r).const_mul 3)) (by
      intro r hr
      have a : 0 ≤ 12*(w r 1+d)-4 := by linarith only [q.late hr.1,(abs_le.mp q.small).1]
      linear_combination (w r 3)^2 * a)
  simp only [Pi.sub_apply] at later
  have h : 0 ≤ penalty (w x) := by unfold penalty; positivity
  have hn : penalty (w 1) ≤ J := q.penalty_fine zero_le_one
  change e-5*J ≤ _
  linarith only [early,later,h,hn]

theorem mark_upper : penalty (w 0)-4*e ≤ (finalR w-2)^2-4*mark w := by
  refine ge_of_tendsto (q.penalty_limit.sub (q.mark_limit.const_mul 4)) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have H := increases hx
    (fun r => (q.penalty_rate r).sub ((q.marker_rate r).const_mul 4)) (by
      intro r hr
      have a : 0 ≤ 4-(w r 1+d) := by linarith only [q.d_le hr.1,(abs_le.mp q.small).2]
      linear_combination 4*(w r 3)^2 * a)
  simpa only [Pi.sub_apply,q.score] using H

theorem far_loss (he : |e| ≤ 1/1000) (hj : 1/10000 ≤ penalty (w 0)) :
    mark w ≤ e-23/1000000 := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  by_contra! h
  have hh : -(1/500) ≤ finalR w-2 ∧ finalR w-2 ≤ 1/500 := by
    have H₁ : -(11/10000) ≤ finalD w*(finalR w-2) := by unfold mark at h; linarith only [hl,h]
    have H₂ := q.marker_final.2
    have hd := q.d_bounds.1
    constructor <;> nlinarith only [H₁,H₂,hd,hu]
  nlinarith only [hh.1,hh.2,q.mark_upper,hj,h]

end Shot
end
end Chain.Tilt
