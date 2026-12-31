import Tilt.Model

/-! # Confinement of all the shots

Two scalar estimates control every shot from the same interval of seeds.
The squared radius stays close to five and the offset penalty stays
below 1/2500 on the entire nonnegative time axis. -/
namespace Chain.Tilt
open Set
noncomputable section

structure Shot (d e : ℝ) (w : Path) : Prop extends Orbit d e w where
  small : Small d

variable {d e l r t : ℝ} {w : Path}

theorem increases {f h : ℝ → ℝ} (hlr : l ≤ r) (der : ∀ t, HasDerivAt f (h t) t)
    (pos : ∀ t ∈ Icc l r, 0 ≤ h t) : f l ≤ f r :=
  Shoot.increasing (d := h) (fun x _ => (der x).hasDerivWithinAt) pos
    (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr

theorem decreases {f h : ℝ → ℝ} (hlr : l ≤ r) (der : ∀ t, HasDerivAt f (h t) t)
    (neg : ∀ t ∈ Icc l r, h t ≤ 0) : f r ≤ f l :=
  Shoot.decreasing (d := h) (fun x _ => (der x).hasDerivWithinAt) neg
    (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr

namespace Shot

variable (q : Shot d e w)
include q

theorem reflect : Shot (-d) (-e) (reverse w) :=
  ⟨q.toOrbit.reflect,q.small.neg⟩


theorem rates (t : ℝ) :
    ∀ i, HasDerivAt (fun t => w t i) (field d (w t) i) t :=
  hasDerivAt_pi.mp (q.ode t)

theorem d_rate (t : ℝ) :
    HasDerivAt (fun t => w t 1) ((w t 2)^2+(w t 3)^2) t := q.rates t 1

theorem d_mono (hlr : l ≤ r) : w l 1 ≤ w r 1 :=
  increases hlr q.d_rate (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem d_pos (ht : 0 ≤ t) : 0 ≤ w t 1 := by
  simpa [q.start.1] using q.d_mono ht

theorem radius_rate (t : ℝ) :
    HasDerivAt (fun t => radius (w t)) (2*d*((w t 2)^2-(w t 3)^2)) t := by
  have H := q.rates t
  refine (((((H 0).pow 2).add ((H 1).pow 2)).add ((H 2).pow 2)).add ((H 3).pow 2)).congr_deriv ?_
  simp [field]
  ring

theorem radial (ht : 0 ≤ t) :
    radius (w 0)-2/100000*w t 1 ≤ radius (w t) ∧
    radius (w t) ≤ radius (w 0)+2/100000*w t 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp q.small
  have hp := sub_nonneg.mpr h₂
  have hm := sub_nonneg.mpr h₁
  constructor
  · have H := increases ht
      (fun r => (q.radius_rate r).add ((q.d_rate r).const_mul (2/100000))) (by
        intro r _
        linear_combination 2*(w r 2)^2 * hm + 2*(w r 3)^2 * hp)
    simp only [Pi.add_apply,q.start.1] at H
    linarith only [H]
  · have H := decreases ht
      (fun r => (q.radius_rate r).sub ((q.d_rate r).const_mul (2/100000))) (by
        intro r _
        linear_combination 2*(w r 2)^2 * hp + 2*(w r 3)^2 * hm)
    simp only [Pi.sub_apply,q.start.1] at H
    linarith only [H]

theorem d_le (ht : 0 ≤ t) : w t 1 ≤ 3 := by
  have h := (q.radial ht).2
  unfold radius at h
  have b := q.start.2.2.1
  unfold radius at b
  nlinarith only [h,b,sq_nonneg (w t 0),sq_nonneg (w t 2),sq_nonneg (w t 3)]

theorem radius_bound (ht : 0 ≤ t) :
    5-1/5000 ≤ radius (w t) ∧ radius (w t) ≤ 5+1/5000 := by
  obtain ⟨l,u⟩ := q.radial ht
  constructor <;> linarith only [l,u,q.d_le ht,q.start.2.1,q.start.2.2.1]

theorem penalty_rate (t : ℝ) :
    HasDerivAt (fun t => penalty (w t)) (-4*(w t 1+d)*(w t 3)^2) t := by
  have H := q.rates t
  refine ((((H 0).sub_const 2).pow 2).add (((H 3).pow 2).const_mul 2)).congr_deriv ?_
  simp [field]
  ring

theorem penalty_bound (ht : 0 ≤ t) : penalty (w t) ≤ 1/2500 := by
  have H := decreases ht
    (fun r => (q.penalty_rate r).sub ((q.d_rate r).const_mul (4/100000))) (by
      intro r hr
      have h := q.d_pos hr.1
      linear_combination 4*(w r 3)^2 * h +
        4*(w r 3)^2 * (abs_le.mp q.small).1 + (4/100000) * sq_nonneg (w r 2))
  simp only [Pi.sub_apply,q.start.1] at H
  linarith only [H,q.d_le ht,q.start.2.2.2]

theorem offset (ht : 0 ≤ t) : 2-1/50 ≤ w t 0 ∧ w t 0 ≤ 2+1/50 := by
  have h := q.penalty_bound ht
  unfold penalty at h
  constructor <;> nlinarith only [h,sq_nonneg (w t 3)]

theorem late (ht : 1 ≤ t) : 1/2 ≤ w t 1 := by
  refine le_trans ?_ (q.d_mono ht)
  by_contra! h
  have H := increases (show (0:ℝ) ≤ 1 by norm_num)
    (fun r => (q.d_rate r).sub ((hasDerivAt_id' r).const_mul (1/2))) (by
      intro r hr
      have a := (q.radius_bound hr.1).1
      have b := q.offset hr.1
      unfold radius at a
      nlinarith only [a,b.1,b.2,q.d_pos hr.1,(q.d_mono hr.2).trans h.le])
  simp only [Pi.sub_apply,q.start.1] at H
  linarith only [H,h]

end Shot
end
end Chain.Tilt
