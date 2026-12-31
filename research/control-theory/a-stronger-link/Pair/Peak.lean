import Pair.Ceiling

/-! # A known static formula behind the two branches

In Wang, Zhang and Jiang, Eq. 4 and Table I (arXiv:2202.06960), multiply the
internal efficiency by the external one. Write X=P+2g and Y=S+2g for the
total linewidths, P and S for the external linewidths, and u,v for twice
the two detunings. The resulting static power transmission is the rational
function below. This algebraic comparison introduces no detuning into the
time-domain equations. -/
namespace Chain
noncomputable section

def attenuation (X Y W u v : ℝ) : ℝ := (W+X*Y-u*v)^2+(X*v+Y*u)^2

def transmission (g K P S u v : ℝ) : ℝ :=
  16*K^2*P*S / attenuation (P+2*g) (S+2*g) (4*K^2) u v

private theorem floor_identity (X Y W u v : ℝ) :
    attenuation X Y W u v = 4*W*(X*Y)+(W-X*Y-u*v)^2+(X*v-Y*u)^2 := by
  unfold attenuation
  ring

private theorem central {X Y W : ℝ} (hX : 0 < X) (hY : 0 < Y) (hW : 0 < W)
    (h : W ≤ X*Y) (u v : ℝ) : (W+X*Y)^2 ≤ attenuation X Y W u v := by
  rcases le_total (u*v) 0 with hneg | hp
  · have hh : W+X*Y ≤ W+X*Y-u*v := by linarith only [hneg]
    exact (pow_le_pow_left₀ (by positivity) hh 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  · unfold attenuation
    linear_combination sq_nonneg (u*v) + sq_nonneg (X*v-Y*u) + 2*(u*v) * h

/-- The peak over two independently chosen static detunings has the same
two branches as the dynamic upper bound. This is purely a formula identity. -/
theorem transmission_peak {g K P S : ℝ} (hg : 0 < g) (hk : 0 < K)
    (hp : 0 < P) (hs : 0 < S) :
    IsGreatest {z | ∃ u v, transmission g K P S u v = z} (envelope g K P S) := by
  let X := P+2*g
  let Y := S+2*g
  let W := 4*K^2
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hw : 0 < W := by unfold W; positivity
  rcases le_or_gt W (X*Y) with h | h
  · rw [envelope,ite_eq_left h]
    constructor
    · exact ⟨0,0,by simp [transmission,attenuation,add_comm]⟩
    · rintro _ ⟨u,v,rfl⟩
      change 16*K^2*P*S / attenuation X Y W u v ≤ 16*K^2*P*S / (X*Y+W)^2
      rw [add_comm (X*Y)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (central hx hy hw h u v)
  · rw [envelope,ite_eq_right h.not_ge]
    have eq : P*S/((P+2*g)*(S+2*g)) = 16*K^2*P*S/(4*W*(X*Y)) := by
      unfold W X Y
      field_simp
      ring
    rw [eq]
    constructor
    · let t := Real.sqrt ((W-X*Y)/(X*Y))
      have ht : X*Y*t^2 = W-X*Y := by
        unfold t
        rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h.le) (by positivity))]
        field_simp
      refine ⟨X*t,Y*t,?_⟩
      change 16*K^2*P*S / attenuation X Y W (X*t) (Y*t) = _
      rw [floor_identity,show W-X*Y-X*t*(Y*t) = 0 by linear_combination -ht,
        show X*(Y*t)-Y*(X*t) = 0 by ring]
      ring
    · rintro _ ⟨u,v,rfl⟩
      change 16*K^2*P*S / attenuation X Y W u v ≤ _
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [floor_identity]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

end
end Chain
