import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import FullOrbit.Test

/-! A bound on the loss per unit angle for each fixed pair of orbits.
No uniform bound as the physical cap increases is required. -/

noncomputable section
namespace FullOrbit
open Set Real OrbitLoss

variable {L F : ℝ} (X Y : Arc L)

lemma ac_q (hx : Capped L F X.t X.q) (hf : 0 < F) :
    AbsolutelyContinuousOnInterval X.q 0 L := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr X.ht) X.cx
  have hp := X.pos z hz
  let B := 1 / (X.x z)^2
  have hb : 0 ≤ B := by unfold B; positivity
  have inc : MonotoneOn (fun s => B*s-X.t s) (Icc 0 L) := by
    apply rising (g := fun s => B - 1 / (X.x s)^2)
      ((continuousOn_id.const_mul B).sub X.ct)
    · intro s hs
      simpa using ((hasDerivAt_id' s).const_mul B).sub (X.dt s hs)
    intro s hs
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hp.le (hmin (Ioo_subset_Icc_self hs)) 2)
  have f (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      dist (X.q t) (X.q s) ≤ F*B*dist t s := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (X.mono hs ht hst)),
      abs_of_nonneg (sub_nonneg.mpr hst),mul_assoc]
    refine (hx.change hs.1 hst ht.2).2.trans (mul_le_mul_of_nonneg_left ?_ hf.le)
    have h := inc hs ht hst
    dsimp at h
    linarith
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨F*B,mul_nonneg hf.le hb⟩)
  rw [uIcc_of_le X.ht]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total t s with h|h
  · exact f t s ht hs h
  rw [dist_comm,dist_comm s]
  exact f s t hs ht h

lemma ac_m (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q) (hf : 0 < F) :
    AbsolutelyContinuousOnInterval (m X Y) 0 L := by
  have eq : m X Y = fun s => (2:ℝ)⁻¹ * (X.q + Y.q) s := by
    ext s
    rw [m,Pi.add_apply,div_eq_inv_mul]
  rw [eq]
  exact ((ac_q X hx hf).add (ac_q Y hy hf)).const_mul _

lemma m_monotone : MonotoneOn (m X Y) (Icc 0 L) :=
  fun _ hs _ ht h => div_le_div_of_nonneg_right
    (add_le_add (X.mono hs ht h) (Y.mono hs ht h)) (by norm_num)

end FullOrbit
