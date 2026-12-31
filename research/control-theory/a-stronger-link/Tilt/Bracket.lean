import Tilt.Limits

/-! # Bracketing the endpoint by an odd initial perturbation

The sign of D(R−2)+CE at late times is controlled by its initial
value e. It decreases at rate 4E². The penalty controls this loss
directly up to time 1 and through its own decay thereafter. -/
namespace Chain.Tilt
open Set Filter Topology
noncomputable section

theorem low_eq (w : Path) : low w = finalR w-finalD w := by unfold finalR finalD; ring

namespace Shot
variable {d e t : ℝ} {w : Path} (q : Shot d e w)
include q

theorem marker_rate (t : ℝ) :
    HasDerivAt (fun t => marker (w t)) (-4*(w t 3)^2) t := by
  have H := q.rates t
  refine (((H 1).mul ((H 0).sub_const 2)).add ((H 2).mul (H 3))).congr_deriv ?_
  simp [field]
  ring

theorem loss_bound (ht : 1 ≤ t) : e-1/500 ≤ marker (w t) ∧ marker (w t) ≤ e := by
  have init : marker (w 0) = e := q.score
  have early := increases (show (0:ℝ) ≤ 1 by norm_num)
    (fun r => (q.marker_rate r).add ((hasDerivAt_id' r).const_mul (1/1250))) (by
      intro r hr
      have H := q.penalty_bound hr.1
      unfold penalty at H
      linarith only [H,sq_nonneg (w r 0-2)])
  have later := increases ht
    (fun r => (q.marker_rate r).sub ((q.penalty_rate r).const_mul 3)) (by
      intro r hr
      have a : 0 ≤ 12*(w r 1+d)-4 := by linarith only [q.late hr.1,(abs_le.mp q.small).1]
      linear_combination (w r 3)^2 * a)
  have c := decreases (zero_le_one.trans ht) q.marker_rate
    (fun _ _ => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  simp only [Pi.add_apply,init] at early
  simp only [Pi.sub_apply] at later
  have h : 0 ≤ penalty (w t) := by unfold penalty; positivity
  exact ⟨by linarith only [early,later,h,q.penalty_bound (show (0:ℝ) ≤ 1 by norm_num)],
    c.trans_eq init⟩

theorem marker_final :
    e-1/500 ≤ finalD w*(finalR w-2) ∧ finalD w*(finalR w-2) ≤ e := by
  have H : Tendsto (fun t => marker (w t)) atTop (𝓝 (finalD w*(finalR w-2))) := by
    simpa [marker] using ((q.d_limit.mul (q.r_limit.sub_const 2)).add
      (q.c_limit.mul q.e_limit))
  exact ⟨ge_of_tendsto H ((eventually_ge_atTop 1).mono fun _ ht => (q.loss_bound ht).1),
    le_of_tendsto H ((eventually_ge_atTop 1).mono fun _ ht => (q.loss_bound ht).2)⟩

theorem radius_final :
    5-1/5000 ≤ (finalR w)^2+(finalD w)^2 ∧ (finalR w)^2+(finalD w)^2 ≤ 5+1/5000 := by
  have H : Tendsto (fun t => radius (w t)) atTop (𝓝 ((finalR w)^2+(finalD w)^2)) := by
    simpa [radius] using ((((q.r_limit.pow 2).add (q.d_limit.pow 2)).add
      (q.c_limit.pow 2)).add (q.e_limit.pow 2))
  exact ⟨ge_of_tendsto H ((eventually_ge_atTop 0).mono fun _ ht => (q.radius_bound ht).1),
    le_of_tendsto H ((eventually_ge_atTop 0).mono fun _ ht => (q.radius_bound ht).2)⟩

theorem r_bounds : 2-1/50 ≤ finalR w ∧ finalR w ≤ 2+1/50 :=
  ⟨ge_of_tendsto q.r_limit ((eventually_ge_atTop 0).mono fun _ ht => (q.offset ht).1),
    le_of_tendsto q.r_limit ((eventually_ge_atTop 0).mono fun _ ht => (q.offset ht).2)⟩

theorem d_bounds : 9/10 ≤ finalD w ∧ finalD w ≤ 11/10 := by
  have h := ge_of_tendsto q.d_limit ((eventually_ge_atTop 1).mono fun _ ht => q.late ht)
  obtain ⟨a,b⟩ := q.r_bounds
  obtain ⟨c,f⟩ := q.radius_final
  constructor <;> nlinarith only [a,b,c,f,h]

theorem low_pos : 0 < low w := by
  rw [low_eq]
  linarith only [q.r_bounds.1,q.d_bounds.2]

theorem left_of (he : e = -1/100) : low w < 1 := by
  have h : finalR w < 2-1/1000 := by
    by_contra! h
    have H := mul_nonneg (show 0 ≤ finalD w by linarith only [q.d_bounds.1]) (sub_nonneg.mpr h)
    linarith only [H,q.marker_final.2,he,q.d_bounds.2]
  have hD : 1 ≤ finalD w := by nlinarith only [h,q.r_bounds.1,q.radius_final.1,q.d_bounds.1]
  rw [low_eq]
  linarith only [h,hD]

theorem right_of (he : e = 1/100) : 1 < low w := by
  have h : 2+1/1000 < finalR w := by
    by_contra! h
    have H := mul_nonneg (show 0 ≤ finalD w by linarith only [q.d_bounds.1]) (sub_nonneg.mpr h)
    linarith only [H,q.marker_final.1,he,q.d_bounds.2]
  have hD : finalD w ≤ 1 := by nlinarith only [h,q.radius_final.2]
  rw [low_eq]
  linarith only [h,hD]

end Shot
end
end Chain.Tilt
