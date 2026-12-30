import PeriodicFlow.UnboundedFamily

/-! Every nonzero coefficient is axial. A mixed output on the first two
axes admits only the two expected ordered pairs. -/
namespace PeriodicFlow

variable {N : ℕ}

theorem multi_amplitude (i : Fin N) :
    (↑(multiSlope N * multiFreq i : ℝ) : ℂ) / (2 * Complex.I) ≠ 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hm := multi_pos i
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by unfold multiSlope; positivity))
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)

theorem multi_coeff (i : Fin N) :
    multiCenter N (axisKey (multiDir i) (multiFreq i)) =
      EuclideanSpace.single (multiVel i)
        ((↑(multiSlope N * multiFreq i : ℝ) : ℂ) / (2 * Complex.I)) := by
  let k := axisKey (multiDir i) (multiFreq i)
  have diff : k ≠ axisKey (multiDir i) (-multiFreq i) := by
    intro eq
    have e := congrFun eq (multiDir i)
    simp [k,axisKey] at e
    have := multi_pos i
    omega
  have coeff : multiWave i k = EuclideanSpace.single (multiVel i)
      ((↑(multiSlope N * multiFreq i : ℝ) : ℂ) / (2 * Complex.I)) := by
    simp only [multiWave,axisWave,Pi.add_apply,axisMode,ite_eq_left (show k = axisKey (multiDir i) (multiFreq i) from rfl),
      ite_eq_right diff,add_zero]
  have active : multiWave i k ≠ 0 := by
    intro eq
    have zero := congrArg (fun z : RefSpace => z (multiVel i)) (coeff.symm.trans eq)
    exact multi_amplitude i (by simpa [EuclideanSpace.single] using zero)
  rw [multiCenter,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact coeff
  exact fun j _ ne => by_contra fun live => ne (multi_disjoint live active)

theorem multi_axial {p : RefGrid} (hp : multiCenter N p ≠ 0) {j : Fin 3} (nz : p j ≠ 0) :
    p = axisKey j (p j) := by
  by_contra off
  apply hp
  rw [multiCenter,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have neq (m : ℤ) : p ≠ axisKey (multiDir i) m := by
    intro eq
    by_cases h : j = multiDir i
    · apply off
      simp [eq,h,axisKey]
    exact nz (by simp [eq,axisKey,h])
  simp [multiWave,axisWave,axisMode,neq]

theorem multi_pair {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {p q : RefGrid}
    (hp : multiCenter N p ≠ 0) (hq : multiCenter N q ≠ 0)
    (eq : p+q = axisKey 0 a + axisKey 1 b) :
    p = axisKey 0 a ∨ p = axisKey 1 b := by
  have e0 := congrFun eq 0
  have e1 := congrFun eq 1
  simp [axisKey] at e0 e1
  by_cases zero : p 0 = 0
  · have nz : q 0 ≠ 0 := by omega
    have one : q 1 = 0 := by rw [multi_axial hq nz]; simp [axisKey]
    have right : p 1 = b := by omega
    exact .inr ((multi_axial hp (right ▸ hb : p 1 ≠ 0)).trans (congrArg (axisKey 1) right))
  have one : p 1 = 0 := by rw [multi_axial hp zero]; simp [axisKey]
  have nz : q 1 ≠ 0 := by omega
  have left : q 0 = 0 := by rw [multi_axial hq nz]; simp [axisKey]
  exact .inl ((multi_axial hp zero).trans (congrArg (axisKey 0) (by omega)))

end PeriodicFlow
