import Band.Direction

/-! # A strict form of the mean-square estimate

The tangent inequality for twice h times the Euclidean norm is
strict already at the center when the prescribed mean is shorter
than h. Integration removes the mixed term by symmetry. -/
namespace Chain.Band
open Set
noncomputable section

private theorem square_integral (h c d e : ℝ) :
    (∫ t in (-h/2)..(h/2), h^2+c^2+(d+e*t)^2) =
      h*(h^2+c^2+d^2+e^2*h^2/12) := by
  let f := fun t => (h^2+c^2+d^2)*t+d*e*t^2+e^2/3*t^3
  have hd (t : ℝ) : HasDerivAt f (h^2+c^2+(d+e*t)^2) t := by
    have x := hasDerivAt_id' t
    refine (((x.const_mul (h^2+c^2+d^2)).add
      ((x.pow 2).const_mul (d*e))).add ((x.pow 3).const_mul (e^2/3))).congr_deriv ?_
    ring
  have hi : Continuous (fun t => h^2+c^2+(d+e*t)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable _ _)]
  unfold f
  ring

theorem strict_norm {h c d e : ℝ} (hh : 0 < h) (center : c^2+d^2 < h^2) :
    2*h*(∫ t in (-h/2)..(h/2), weight c d e t) <
      h*(h^2+c^2+d^2+e^2*h^2/12) := by
  have hc : Continuous (fun t => h^2+c^2+(d+e*t)^2) := by fun_prop
  rw [← square_integral,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith only [hh]) (continuous_const.mul (weight_cont c d e)).continuousOn
    hc.continuousOn ?_ ?_
  · intro t _
    have H : (weight c d e t)^2 = c^2+(d+e*t)^2 := Real.sq_sqrt (by positivity)
    linarith only [H,sq_nonneg (h-weight c d e t)]
  · refine ⟨0,⟨by linarith only [hh],by linarith only [hh]⟩,?_⟩
    have H : (weight c d e 0)^2 = c^2+(d+e*0)^2 := Real.sq_sqrt (by positivity)
    have he : weight c d e 0 ≠ h := by
      intro eq
      rw [eq] at H
      linarith only [H,center]
    linarith only [H,sq_pos_of_ne_zero (sub_ne_zero.mpr he)]

theorem bessel {h c d m : ℝ} (hh : 0 < h) (center : c^2+d^2 < h^2)
    (support : ∀ a b e, a*c+b*d+e*m ≤ ∫ t in (-h/2)..(h/2), weight a b e t) :
    c^2+d^2+12*m^2/h^2 < h^2 := by
  let e := 12*m/h^2
  have H := (mul_le_mul_of_nonneg_left (support c d e)
    (show 0 ≤ 2*h by positivity)).trans_lt (strict_norm hh center)
  have h₁ : e^2*h^2/12 = 12*m^2/h^2 := by unfold e; field_simp
  have h₂ : e*m = 12*m^2/h^2 := by unfold e; ring
  rw [h₁,h₂] at H
  apply lt_of_mul_lt_mul_left _ hh.le
  linarith only [H]

end
end Chain.Band
