import Band.Direction
import Band.Principle

/-! # The control errors enter through two bounded rows

Each error multiplies a linear combination of a and b. Its two
coefficients depend only on x and y, which stay in the unit ball.
No bound on a pointwise control amplitude is used. -/
namespace Chain.Band.Scale
open Set
noncomputable section

variable {g K P S : ℝ} (q : Scale g K P S)

private def aa (c d e x y : ℝ) : ℝ :=
  (c-weight c d e (q.progress x y))*q.M^2+2*e*q.M*q.N*K

private def ab (e x : ℝ) : ℝ := -2*e*q.M^2*q.N*x

private def ba (e y : ℝ) : ℝ := 2*e*q.M*q.N^2*y

private def bb (c d e x y : ℝ) : ℝ :=
  (-c-weight c d e (q.progress x y))*q.N^2 +
    (d-e*(S-P)/2)*2*g*q.M*q.N/K-2*e*q.M*q.N*K

private theorem factor (c d e x a b y p s : ℝ) :
    q.derived c d e x a b y p s =
      (c*((q.M*a)^2-(q.N*b)^2)+(d+e*q.progress x y)*(2*(q.M*a)*(q.N*b))-
        weight c d e (q.progress x y)*((q.M*a)^2+(q.N*b)^2)) +
      (p/q.M-a)*(q.aa c d e x y*a+q.ab e x*b) +
      (s/q.N-b)*(q.ba e y*a+q.bb c d e x y*b) := by
  have hm := q.hm
  have hn := q.hn
  have hk := q.hk
  generalize he : weight c d e (q.progress x y) = L
  unfold derived aa ab ba bb
  rw [he]
  unfold progress
  field_simp
  ring_nf
  rw [q.pump]; ring

private theorem cauchy {A B C D j a b p s L : ℝ} (h : A^2+B^2+C^2+D^2 ≤ L) :
    2*j*(p*(A*a+B*b)+s*(C*a+D*b)) ≤ j^2*L*(a^2+b^2) + (p^2+s^2) := by
  linear_combination j^2*(a^2+b^2)*h + sq_nonneg (p-j*(A*a+B*b)) +
    sq_nonneg (s-j*(C*a+D*b)) + j^2*sq_nonneg (A*b-B*a) + j^2*sq_nonneg (C*b-D*a)

theorem test (c d e : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ q.Test (q.support c d e) C := by
  let L := fun w : ℝ × ℝ => (q.aa c d e w.1 w.2)^2+(q.ab e w.1)^2+
    (q.ba e w.2)^2+(q.bb c d e w.1 w.2)^2
  have hc : Continuous L := by
    unfold L aa ab ba bb weight progress
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (-1) 1 ×ˢ Icc (-1) 1))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro l r p s z hz iz t ht
  refine ⟨_,q.derivative c d e hz t ht,?_⟩
  intro j hj
  have H := Rigidity.state_bound q.hg hz iz ht
  unfold population at H
  have w : (z.x t,z.y t) ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
    have ball : (z.x t)^2+(z.y t)^2 ≤ 1 := by
      linarith only [H,sq_nonneg (z.a t),sq_nonneg (z.b t)]
    exact ⟨⟨by nlinarith only [ball,sq_nonneg (z.y t)],by nlinarith only [ball,sq_nonneg (z.y t)]⟩,
      ⟨by nlinarith only [ball,sq_nonneg (z.x t)],by nlinarith only [ball,sq_nonneg (z.x t)]⟩⟩
  have h := hC _ w
  rw [Real.norm_eq_abs] at h
  have b := (le_abs_self _).trans (h.trans (le_max_left C 0))
  rw [factor,add_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_of_nonpos_left
    (angular c d e _ _ _)) (by positivity)) ?_
  exact cauchy b

end
end Chain.Band.Scale
