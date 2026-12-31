import Pair.Ceiling

/-! # A common fluence budget

Instead of fixing each cap, choose a reference F equal to half of the total
energy available. A suitable ratio m between the intermediate amplitudes
lets the same cost c be used for comparing the actual split to the equal split. -/
namespace Chain
noncomputable section

/-- Attainable populations under a bound on the sum of the expenditures. -/
def pooled (g K U : ℝ) : Set ℝ :=
  {u | ∃ (l r : ℝ) (p s : ℝ → ℝ) (z : Amplitudes), l ≤ r ∧ Continuous p ∧
    Continuous s ∧ Prepared z l ∧ Motion g K p s l r z ∧
    fluence p l r+fluence s l r ≤ U ∧ (z.y r)^2 = u}

theorem pool_contains (g K F : ℝ) : joint g K F F ⊆ pooled g K (2*F) := by
  rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,bp,bs,rfl⟩
  exact ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,by linarith only [bp,bs],rfl⟩

/-- A ratio and a cost calibrated at a common reference fluence F. -/
structure Balance (g K F m c : ℝ) : Prop where
  positive : 0 < m
  cost : 0 ≤ c
  rest : c ≤ 2*g
  link : (2*g-c)*m = K*(m^2-1)
  value : envelope g K F F = (F/((F+c)*m))^2

/-- The receiving amplitude is rescaled only above the matching line. -/
def ratio (g K F : ℝ) : ℝ :=
  if 4*K^2 ≤ (F+2*g)*(F+2*g) then (F+2*g)/(2*K) else 1

/-- The cost vanishes at the unrestricted threshold. -/
def charge (g K F : ℝ) : ℝ :=
  if 4*K^2 ≤ (F+2*g)*(F+2*g) then (4*(g^2+K^2)-F^2)/(2*(F+2*g)) else 2*g

variable {g K F m c P S x y l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

theorem charge_pos (hg : 0 < g) (hF : 0 < F) (cap : F^2 < 4*(g^2+K^2)) :
    0 < charge g K F := by
  unfold charge
  split
  · exact div_pos (sub_pos.mpr cap) (by positivity)
  · positivity

theorem balance (hg : 0 < g) (hk : 0 < K) (hF : 0 < F)
    (cap : F^2 ≤ 4*(g^2+K^2)) :
    Balance g K F (ratio g K F) (charge g K F) := by
  unfold ratio charge
  split
  · rename_i h
    refine ⟨by positivity,div_nonneg (sub_nonneg.mpr cap) (by positivity),?_,?_,?_⟩
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith only [h]
    · field_simp
      ring
    · rw [envelope,ite_eq_left h]
      have he : (F+(4*(g^2+K^2)-F^2)/(2*(F+2*g)))*((F+2*g)/(2*K)) =
          ((F+2*g)*(F+2*g)+4*K^2)/(4*K) := by field_simp; ring
      rw [he,div_div_eq_mul_div,div_pow]
      ring
  · rename_i h
    refine ⟨one_pos,by positivity,le_rfl,by ring,?_⟩
    rw [envelope,ite_eq_right h,mul_one,div_pow]
    ring

namespace Balance

/-- One overlap inequality gives a family of constraints, independently of
the actual energy spent by either control. -/
theorem occupations (b : Balance g K F m c) (hlr : l ≤ r)
    (hz : Motion g K p s l r z) (iz : Prepared z l) :
    (z.x r)^2 + m^2*(z.y r)^2 + c*fluence z.a l r + m^2*c*fluence z.b l r ≤ 1 := by
  have loss := hz.loss hlr
  have flow := hz.flow hlr
  obtain ⟨hx,ha,hb,hy⟩ := iz
  simp only [population,right,hx,ha,hb,hy] at loss flow
  have rest := sub_nonneg.mpr b.rest
  have H := square_integral hlr hz.a_cont hz.b_cont 1 m
  linear_combination loss + (m^2-1) * flow + (2*g-c) * H +
    sq_nonneg (z.a r) + sq_nonneg (m*z.b r) - 2 * cross z.a z.b l r * b.link

end Balance
end
end Chain
