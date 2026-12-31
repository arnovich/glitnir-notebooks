import FullOrbit.BudgetTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Velocity and physical radius bounds. A comparison with frozen loss
works for continuous monotone drivers, including singular ones. -/

noncomputable section
namespace FullOrbit.Budget
open Set Real

variable {L p s : ℝ} {X Y : Arc L}

theorem energy (X : Arc L) (hp : p ∈ Icc 0 L) :
    X.p p ^ 2 + X.x p ^ 2 ≤ 1 := by
  let G := fun t => X.p t ^ 2 + X.x t ^ 2 + 2*(1-X.q t)*(1-X.x t)
  have cg : ContinuousOn G (Icc 0 L) :=
    ((X.cp.pow 2).add (X.cx.pow 2)).add
      ((continuousOn_const.mul (continuousOn_const.sub X.cq)).mul (continuousOn_const.sub X.cx))
  have hg : G p ≤ G 0 := by
    apply LongWind.touched hp.1 (cg.mono (Icc_subset_Icc_right hp.2))
    intro t ht
    have hu : t ∈ Ioo 0 L := ⟨ht.1,ht.2.trans_le hp.2⟩
    refine ⟨fun s => X.p s ^ 2 + X.x s ^ 2 + 2*(1-X.q t)*(1-X.x s),?_,rfl,?_⟩
    · convert (((X.dp t hu).pow 2).add ((X.dx t hu).pow 2)).add
        (((X.dx t hu).const_sub 1).const_mul (2*(1-X.q t))) using 1
      ring
    intro s hs
    have hv : s ∈ Icc 0 L := ⟨ht.1.le.trans hs.1,hs.2.trans hp.2⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left
        (X.mono (Ioo_subset_Icc_self hu) hv hs.1) _) (by norm_num))
      (sub_nonneg.mpr (X.one _ hv)))
  have hq := (X.mono hp (right_mem_Icc.mpr X.ht) hp.2).trans X.loss.le
  simp [G,X.x0,X.p0] at hg
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr hq)) (sub_nonneg.mpr (X.one p hp)))).trans hg

lemma speed (X : Arc L) (hp : p ∈ Icc 0 L) : X.p p ≤ 1 := by
  nlinarith [energy X hp,sq_nonneg (X.x p)]

private def potential (x : ℝ) := √(1-x^2)/x + arcsin x

private lemma potential_le {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    1/x ≤ potential x := by
  have ha := Real.sin_le (Real.arcsin_nonneg.mpr hx.le)
  rw [Real.sin_arcsin (by linarith) h] at ha
  have hn : 0 ≤ 1-x^2 := by nlinarith
  have he := sq_sqrt hn
  have hs : √(1-x^2) ≤ 1 := by nlinarith [sq_nonneg x]
  unfold potential
  rw [add_comm (_/x) (arcsin x),← sub_le_iff_le_add,← sub_div,div_le_iff₀ hx]
  nlinarith [mul_le_mul_of_nonneg_right ha hx.le,
    mul_le_mul_of_nonneg_left hs (sqrt_nonneg (1-x^2))]

private lemma potential_deriv (X : Arc L) (hs : s ∈ Ioo 0 L) (h : X.x s < 1) :
    HasDerivAt (fun t => potential (X.x t)) (X.p s*√(1-X.x s^2)/(X.x s)^2) s := by
  have hx := X.pos s (Ioo_subset_Icc_self hs)
  have hn : 0 < 1-X.x s^2 := by nlinarith
  have hp := Real.sqrt_pos.mpr hn
  have hi := X.dx s hs
  convert (((((hi.pow 2).const_sub 1).sqrt hn.ne').div hi hx.ne').add
    ((Real.hasDerivAt_arcsin (by linarith : X.x s ≠ -1) h.ne).comp s hi)) using 1
  · rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem delay_radius (X : Arc L) (hs : s ∈ Icc 0 L) :
    1/X.x s ≤ X.t s-s+π/2 := by
  have cx := X.cx.mono (Icc_subset_Icc_right hs.2)
  have hc : IsClosed (Icc 0 s ∩ X.x ⁻¹' {1}) :=
    cx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨a,⟨ha,he⟩,hm⟩ := (isCompact_Icc.of_isClosed_subset hc inter_subset_left).exists_isGreatest
    ⟨0,left_mem_Icc.mpr hs.1,X.x0⟩
  change X.x a = 1 at he
  let G := fun t => X.t t-t-potential (X.x t)
  have cg : ContinuousOn G (Icc 0 L) := by
    have cx := X.cx
    have ct := X.ct
    have nz (t : ℝ) (ht : t ∈ Icc 0 L) := (X.pos _ ht).ne'
    unfold G potential
    fun_prop (disch := exact nz _ ‹_›)
  have mg : MonotoneOn G (Icc a s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => (1/X.x t^2-1)-X.p t*√(1-X.x t^2)/X.x t^2)
      (convex_Icc _ _) (cg.mono (Icc_subset_Icc ha.1 hs.2))
    · rw [interior_Icc]
      intro t ht
      have hu : t ∈ Ioo 0 L := ⟨ha.1.trans_lt ht.1,ht.2.trans_le hs.2⟩
      have hv : X.x t < 1 := lt_of_le_of_ne (X.one t (Ioo_subset_Icc_self hu))
        (fun e => ht.1.not_ge (hm ⟨⟨hu.1.le,ht.2.le⟩,e⟩))
      exact (((X.dt t hu).sub (hasDerivAt_id' t)).sub
        (potential_deriv X hu hv)).hasDerivWithinAt
    rw [interior_Icc]
    intro t ht
    have hu : t ∈ Icc 0 L := ⟨ha.1.trans ht.1.le,ht.2.le.trans hs.2⟩
    have hx := X.pos t hu
    have hn := energy X hu
    have he := sq_sqrt (show 0 ≤ 1-X.x t^2 by linarith [sq_nonneg (X.p t)])
    field_simp
    nlinarith [sq_nonneg (X.p t - √(1-X.x t^2))]
  have hh := mg (left_mem_Icc.mpr ha.2) (right_mem_Icc.mpr ha.2) ha.2
  have hd := X.delay (left_mem_Icc.mpr X.ht) ⟨ha.1,ha.2.trans hs.2⟩ ha.1
  have hb := potential_le (X.pos s hs) (X.one s hs)
  simp [G,he,show potential 1 = π/2 by simp [potential]] at hh
  simp [X.t0] at hd
  linarith

theorem radius (hx : X.t L ≤ 2*π) (hp : p ∈ Icc 0 L) (hs : s ∈ Icc 0 p) :
    1/X.x s ≤ 2*π-p+π/2 := by
  have hu : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans hp.2⟩
  have hd := X.delay hu (right_mem_Icc.mpr X.ht) hu.2
  dsimp at hd
  linarith [delay_radius X hu,hp.2]

theorem mean_radius (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π)
    (hp : p ∈ Icc 0 L) (hs : s ∈ Icc 0 p) : 1/rho X Y s ≤ 2*π-p+π/2 := by
  have hu : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans hp.2⟩
  rcases le_total (X.x s) (Y.x s) with h|h
  · exact (one_div_le_one_div_of_le (X.pos s hu) (by unfold rho; linarith)).trans
      (radius hx hp hs)
  exact (one_div_le_one_div_of_le (Y.pos s hu) (by unfold rho; linarith)).trans
    (radius hy hp hs)

end FullOrbit.Budget
