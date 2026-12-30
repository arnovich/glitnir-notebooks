import PeriodicFlow.MultiPair

/-! The mixed frequencies from the first two axes start empty and have
nonzero projected nonlinear forcing even after summing all ordered pairs. -/
namespace PeriodicFlow

variable {N : ℕ}

theorem multi_interaction (i j : Fin N) (hi : multiDir i = 0) (hj : multiDir j = 1) :
    let k := axisKey 0 (multiFreq i) + axisKey 1 (multiFreq j)
    multiCenter N k = 0 ∧ flux refDirection (multiCenter N) k ≠ 0 := by
  let p := axisKey 0 (multiFreq i)
  let q := axisKey 1 (multiFreq j)
  have a := (multi_pos i).ne'
  have b := (multi_pos j).ne'
  have row : (p+q) 0 ≠ 0 := by simp [p,q,axisKey,a]
  have col : (p+q) 1 ≠ 0 := by simp [p,q,axisKey,b]
  have nz : p+q ≠ 0 := fun eq => row (congrFun eq 0)
  have ne : p ≠ q := by
    intro eq
    simpa [p,q,axisKey,a] using congrFun eq 0
  constructor
  · by_contra active
    exact col (by rw [multi_axial active row]; simp [axisKey])
  refine smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (show bilinear refDirection (multiCenter N) (multiCenter N) (p+q) ≠ 0 from ?_)
  have flip : weightedPair refDirection (multiCenter N) (multiCenter N) (p+q) q =
      weightedPair refDirection (multiCenter N) (multiCenter N) (p+q) p := by
    simp only [weightedPair,add_sub_cancel_left,add_sub_cancel_right]
    rw [add_comm (_ • _) (_ • _)]
  rw [bilinear,tsum_eq_sum (s := {p,q}),Finset.sum_pair ne,flip,← two_smul ℂ]
  · have vi : multiVel i = 1 := by
      have h := congrArg Fin.val hi
      apply Fin.ext
      simp [multiDir,multiVel] at h ⊢
      omega
    have vj : multiVel j = 2 := by
      have h := congrArg Fin.val hj
      apply Fin.ext
      simp [multiDir,multiVel] at h ⊢
      omega
    have u := multi_coeff i
    have v := multi_coeff j
    rw [hi,vi] at u
    rw [hj,vj] at v
    rw [weightedPair,ite_eq_right nz,add_sub_cancel_left]
    unfold p q
    rw [u,v,projected_pair]
    refine smul_ne_zero (by norm_num) (smul_ne_zero (by norm_num)
      (smul_ne_zero (mul_ne_zero (multi_amplitude i) (multi_amplitude j)) ?_))
    intro zero
    have proj := projected_sq (p+q) nz 1 2 (by decide)
    unfold p q at proj
    rw [zero,norm_zero,direction_sq,direction_sq] at proj
    simp [axisKey,latticeSq] at proj
    have hi' := multi_pos i
    have hj' := multi_pos j
    exact (ne_of_lt (by positivity)) proj
  intro t off
  by_cases first : multiCenter N t = 0
  · simp [weightedPair,first,leray]
  have second : multiCenter N (p+q-t) = 0 := by
    by_contra active
    apply off
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact multi_pair a b first active (add_sub_cancel ..)
  simp [weightedPair,second,leray]

theorem multi_first (size : 2 ≤ N) :
    let k := axisKey 0 1 + axisKey 1 32
    multiCenter N k = 0 ∧ flux refDirection (multiCenter N) k ≠ 0 := by
  exact multi_interaction (N := N) ⟨0,by omega⟩ ⟨1,size⟩ rfl rfl

end PeriodicFlow
