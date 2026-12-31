import FullOrbit.Recover

/-!
A weight from the cumulative monotone driver gives strict contraction
even when the rate bound is large or the driver has corners.
-/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory

variable {L : ℝ} {X Y : Arc L}

/-- A causal weight strictly majorizes every kernel of size at most two. -/
structure Barrier (X Y : Arc L) (back : Bool) where
  S : ℝ → ℝ
  cont : ContinuousOn S (Icc 0 L)
  pos : ∀ s ∈ Icc 0 L, 0 < S s
  bound : ∀ p x, 0 ≤ p → p ≤ x → x ≤ L →
    (∫ s in p..x, 2 * gain X Y s * S s) < (if back then S p else S x)

private lemma exp_ac (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (A : ℝ) :
    AbsolutelyContinuousOnInterval (fun s => exp (A*m X Y s)) 0 L := by
  let I := Icc (m X Y 0) (m X Y L)
  have hc : ContDiffOn ℝ 1 (fun s => exp (A*s)) I := by fun_prop
  obtain ⟨_,ha⟩ := hc.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  apply ha.comp_absolutelyContinuousOnInterval _ hm
  rw [uIcc_of_le X.ht]
  intro s hs
  exact ⟨m_monotone X Y (left_mem_Icc.mpr X.ht) hs hs.1,
    m_monotone X Y hs (right_mem_Icc.mpr X.ht) hs.2⟩

private lemma exp_integral (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (A p x : ℝ) (hp : 0 ≤ p) (hpx : p ≤ x) (hx : x ≤ L) :
    (∫ s in p..x, A*deriv (m X Y) s*exp (A*m X Y s)) =
      exp (A*m X Y x)-exp (A*m X Y p) := by
  have sub : uIcc p x ⊆ uIcc 0 L := by
    rw [uIcc_of_le hpx,uIcc_of_le X.ht]
    exact Icc_subset_Icc hp hx
  refine Eq.trans ?_ ((exp_ac hm A).mono sub).integral_deriv_eq_sub
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hm.ae_differentiableAt] with s hd hs
  symm
  apply HasDerivAt.deriv
  simpa only [mul_comm] using ((hd (sub (uIoc_subset_uIcc hs))).hasDerivAt.const_mul A).exp

lemma exists_barrier (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (back : Bool) : Nonempty (Barrier X Y back) := by
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr X.ht) (cR X Y)
  let A := if back then -(2*R X Y u) else 2*R X Y u
  let S := fun s => exp (A*m X Y s)
  have cs : ContinuousOn S (Icc 0 L) := by simpa only [uIcc_of_le X.ht] using (exp_ac hm A).continuousOn
  refine ⟨S,cs,fun _ _ => exp_pos _,?_⟩
  intro p x hp hpx hx
  have sub : uIcc p x ⊆ uIcc 0 L := by
    rw [uIcc_of_le hpx,uIcc_of_le X.ht]
    exact Icc_subset_Icc hp hx
  have cs' : ContinuousOn S (uIcc p x) := by
    apply cs.mono
    rwa [uIcc_of_le X.ht] at sub
  have h := (hm.intervalIntegrable_deriv.mono_set sub).const_mul (2*R X Y u)
  have aux : (∫ s in p..x, 2*gain X Y s*S s) ≤
      ∫ s in p..x, (2*R X Y u)*deriv (m X Y) s*S s := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpx
      ((((gain_integrable hm).mono_set sub).const_mul _).mul_continuousOn cs')
      (h.mul_continuousOn cs') ?_
    intro s hs
    have hi : s ∈ Ioo 0 L := ⟨hp.trans_lt hs.1,hs.2.trans_le hx⟩
    have hn : 0 ≤ deriv (m X Y) s := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hi.1 hi.2)]
      exact (m_monotone X Y).derivWithin_nonneg
    unfold gain
    rw [← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by gcongr; exact hu (Ioo_subset_Icc_self hi)) hn)
      (exp_pos _).le
  apply lt_of_le_of_lt aux
  have eq := exp_integral hm A p x hp hpx hx
  change (∫ s in p..x, A*deriv (m X Y) s*S s) = S x - S p at eq
  cases back
  · have hA : A = 2*R X Y u := rfl
    rw [← hA,eq,ite_eq_right (by decide)]
    exact sub_lt_self _ (exp_pos _)
  have hA : A = -(2*R X Y u) := rfl
  simp only [hA, neg_mul, intervalIntegral.integral_neg] at eq
  rw [ite_eq_left rfl]
  linarith [show 0 < S x from exp_pos _]

end FullOrbit
