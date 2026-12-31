import Band.Rows

/-! # The angular support inequality at a sharp endpoint

The bound has three free real coefficients. It concerns a supremum,
even when no actual pulse pair reaches the claimed endpoint. -/
namespace Chain.Band.Scale
noncomputable section

variable {g K P S : ℝ} (q : Scale g K P S)

/-- The square of K in units of the matching strength. -/
def ratio (g K P S : ℝ) : ℝ := 4*K^2/((P+2*g)*(S+2*g))

def mass : ℝ := q.M*(S+2*g)*q.A/K

def tilt : ℝ := (S-P)*(ratio g K P S-1)*q.mass/2

theorem mass_pos : 0 < q.mass :=
  div_pos (mul_pos (mul_pos q.hm (add_pos q.hs (mul_pos zero_lt_two q.hg))) q.ha) q.hk

theorem mass_square : q.mass^2*ratio g K P S = 4*P*S := by
  have hm := q.hm
  have hk := q.hk
  have hg := q.hg
  have hs := q.hs
  rw [mass,ratio,← q.pump]
  field_simp
  exact q.matchOutput.trans (mul_comm _ _)

private theorem overlap_end : q.overlap 0 q.A = q.mass := by
  have hk := q.hk
  unfold overlap mass
  field_simp
  linear_combination q.M*q.A*q.stokes

private theorem moment_end : q.moment q.left 0 0 q.A = (S-P)*ratio g K P S*q.mass/2 := by
  have hk := q.hk
  have hm := q.hm
  have hg := q.hg
  have hs := q.hs
  have h : q.moment q.left 0 0 q.A = 2*K*(S-P)*q.A := by
    unfold moment
    apply mul_left_cancel₀ hm.ne'
    linear_combination 2*K*q.N*q.endpoint+2*K*q.output-2*K*q.M*q.A*q.pump
  rw [h,ratio,mass,← q.pump]
  field_simp
  ring

theorem support_bound (sharp : IsLUB (joint g K P S) (envelope g K P S))
    (c d e : ℝ) :
    c*(P-S)+d*q.mass+e*q.tilt ≤
      ∫ t in (-(P+S)/2)..((P+S)/2), weight c d e t := by
  obtain ⟨C,hC,h⟩ := q.test c d e
  have H := q.necessary sharp hC h (q.continuous c d e)
  have init : q.support c d e 1 0 0 0 = 0 := by
    have zero : q.progress 1 0 = -(P+S)/2 := by unfold progress; ring
    rw [support,zero,intervalIntegral.integral_same]
    simp [difference,overlap,moment]
  have finish : q.progress q.left q.A = (P+S)/2 := by
    rw [progress,q.endpoint,q.stokes]
    ring
  have t : q.difference q.left q.A = P-S := by rw [difference,q.endpoint,q.stokes]
  rw [init,support,t,q.overlap_end,q.moment_end,finish] at H
  unfold tilt
  linear_combination H

end
end Chain.Band.Scale
