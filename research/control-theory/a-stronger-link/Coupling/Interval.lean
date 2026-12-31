import Coupling.Location
import Coupling.Units
import Strip.Exact

/-! # A whole interval of optimal couplings at fixed unequal caps

In physical units the arithmetic strip can be tested after dividing
the budgets and damping by c. A rational example verifies all tests
simultaneously for every K in a nondegenerate interval. -/
namespace Chain
open Set
noncomputable section

variable {g K P S d c : ℝ}

/-- The scaled version of the exact strip theorem. The tilt d is
fixed by the two budgets and the loss. -/
theorem optimal_strip (hc : 0 < c) (hd : 0 < d) (hu : d ≤ 1/100000)
    (rel : (2-d)*S*(S+2*g) = (2+d)*P*(P+2*g))
    (nearby : (5-9/100000)*c^2 ≤ ((2+d)*(g+P)^2+(2-d)*g^2)/4 ∧
      ((2+d)*(g+P)^2+(2-d)*g^2)/4 ≤ (5+9/100000)*c^2)
    (hp : 9/5*c ≤ P ∧ P ≤ 11/5*c ∧
      (2-1/50000)*c ≤ g+P/2 ∧ g+P/2 ≤ (2-1/100000)*c)
    (hs : 9/5*c ≤ S ∧ S ≤ 11/5*c ∧
      (2-1/50000)*c ≤ g+S/2 ∧ g+S/2 ≤ (2-1/100000)*c) :
    c*Real.sqrt (4-d^2) ∈ optimal_couplings g P S := by
  have fit (B : ℝ) (h : 9/5*c ≤ B ∧ B ≤ 11/5*c ∧
      (2-1/50000)*c ≤ g+B/2 ∧ g+B/2 ≤ (2-1/100000)*c) :
      9/5 ≤ B/c ∧ B/c ≤ 11/5 ∧
      2-1/50000 ≤ g/c+(B/c)/2 ∧ g/c+(B/c)/2 ≤ 2-1/100000 := by
    rw [show g/c+B/c/2 = (g+B/2)/c by ring]
    exact ⟨(le_div_iff₀ hc).mpr h.1,(div_le_iff₀ hc).mpr h.2.1,
      (le_div_iff₀ hc).mpr h.2.2.1,(div_le_iff₀ hc).mpr h.2.2.2⟩
  have eq : (2-d)*(S/c)*(S/c+2*(g/c)) = (2+d)*(P/c)*(P/c+2*(g/c)) := by
    field_simp
    exact rel
  have hx : |((2+d)*(g/c+P/c)^2+(2-d)*(g/c)^2)/4-5| ≤ 9/100000 := by
    rw [show ((2+d)*(g/c+P/c)^2+(2-d)*(g/c)^2)/4 =
      (((2+d)*(g+P)^2+(2-d)*g^2)/4)/c^2 by ring,abs_le]
    constructor
    · have h := (le_div_iff₀ (sq_pos_of_pos hc)).mpr nearby.1
      linarith only [h]
    · have h := (div_le_iff₀ (sq_pos_of_pos hc)).mpr nearby.2
      linarith only [h]
  have H := sharp_strip hd hu eq hx (fit P hp) (fit S hs)
  rw [normalized hc] at H
  have same : P/c*(S/c)/((P/c+2*(g/c))*(S/c+2*(g/c))) =
      P*S/((P+2*g)*(S+2*g)) := by
    rw [show P/c+2*(g/c) = (P+2*g)/c by ring,show S/c+2*(g/c) = (S+2*g)/c by ring,
      div_mul_div_comm,div_mul_div_comm,div_div_div_cancel_right₀ (by positivity)]
  exact ⟨by positivity,same ▸ H⟩

namespace Coupling

private theorem adjusted (h : K ∈ Icc (1999999/1000000 : ℝ) (2000001/1000000)) :
    let d : ℝ := 2999974/999980500085
    ∃ c ∈ Icc (999999/1000000 : ℝ) (1000001/1000000), K = c*Real.sqrt (4-d^2) := by
  intro d
  let k := Real.sqrt (4-d^2)
  have hk : 0 < k := Real.sqrt_pos.mpr (by unfold d; norm_num)
  have hk' : k^2 = 4-d^2 := Real.sq_sqrt (by unfold d; norm_num)
  have lo : 19999999/10000000 ≤ k := by unfold d at hk'; nlinarith only [hk',hk]
  have hi : k ≤ 2 := by nlinarith only [hk',sq_nonneg d]
  refine ⟨K/k,⟨(le_div_iff₀ hk).mpr ?_,(div_le_iff₀ hk).mpr ?_⟩,(div_mul_cancel₀ _ hk.ne').symm⟩
  · linarith only [h.1,hi]
  · linarith only [h.2,lo]

end Coupling

/-- At fixed g=1, P=1.999972 and S=1.999976 the full closed interval
1.999999 ≤ K ≤ 2.000001 meets the simple ceiling. -/
theorem exact_interval :
    Icc (1999999/1000000 : ℝ) (2000001/1000000) ⊆
      optimal_couplings 1 (1999972/1000000) (1999976/1000000) := by
  intro K hK
  obtain ⟨c,hc,rfl⟩ := Coupling.adjusted hK
  have a : 0 < c := by linarith only [hc.1]
  have r := pow_le_pow_left₀ a.le hc.2 2
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 999999/1000000) hc.1 2
  refine optimal_strip a (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · constructor <;> linarith only [r,l]
  · refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hc.1,hc.2]
  · refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hc.1,hc.2]

end
end Chain
