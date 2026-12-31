import Pair.Balanced

/-! # The loss from an uneven split -/
namespace Chain
noncomputable section

variable {g K F P S m c z : ℝ}

/-- Bound obtained by keeping the two actual caps but a common reference F. -/
def split_bound (g K F P S : ℝ) : ℝ :=
  P*S / ((P+charge g K F)*(S+charge g K F)*(ratio g K F)^2)

theorem split_upper (hg : 0 < g) (hk : 0 < K) (hF : 0 < F)
    (cap : F^2 ≤ 4*(g^2+K^2)) (hP : 0 < P) (hS : 0 < S)
    (hz : z ∈ joint g K P S) : z ≤ split_bound g K F P S := by
  obtain ⟨l,r,p,s,w,hlr,hp,hs,iz,hw,bp,bs,rfl⟩ := hz
  have b := balance hg hk hF cap
  have H := b.occupations hlr hw iz
  have hi := capped_cross hlr hp hw.a_cont hP bp
  have ho := capped_cross hlr hs hw.b_cont hS bs
  rw [hw.source hlr hp,iz.1] at hi
  rw [hw.signal hlr hs,iz.2.2.2,sub_zero] at ho
  have hc := b.cost
  have hm := b.positive
  have upper := remove_occupations (L := 1) (U := (ratio g K F)^2) (D := charge g K F)
    (E := (ratio g K F)^2*charge g K F) hP hS one_pos hc (by positivity)
    hi ho (by linarith only [H])
  apply (le_div_iff₀' (by positivity)).mpr
  linear_combination upper

private theorem product_lt (hF : 0 < F) (hP : 0 < P) (hS : 0 < S)
    (hm : 0 < m) (hc : 0 < c) (budget : P+S ≤ 2*F) (hne : P ≠ S) :
    P*S/((P+c)*(S+c)*m^2) < (F/((F+c)*m))^2 := by
  rw [div_pow]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have gap := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linear_combination ((2*c*F+c^2)*m^2/4) * gap +
    ((2*c*F*(P+S)+c^2*(2*F+P+S))*m^2/4) * budget

/-- Unequal positive caps strictly reduce the supremum compared to
an equal division of the same total, below the unrestricted threshold. -/
theorem unbalanced (hg : 0 < g) (hk : 0 < K) (hF : 0 < F)
    (cap : F^2 < 4*(g^2+K^2)) (hP : 0 < P) (hS : 0 < S)
    (budget : P+S ≤ 2*F) (hne : P ≠ S) :
    (∀ z ∈ joint g K P S, z ≤ split_bound g K F P S) ∧
      split_bound g K F P S < envelope g K F F := by
  have b := balance hg hk hF cap.le
  refine ⟨fun _ => split_upper hg hk hF cap.le hP hS, ?_⟩
  rw [b.value]
  exact product_lt hF hP hS b.positive (charge_pos hg hF cap) budget hne

end
end Chain
