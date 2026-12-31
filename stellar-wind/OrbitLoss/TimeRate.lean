import Mathlib.Analysis.Real.Pi.Bounds
import OrbitLoss.Newton

/-!
# An example with a rate specified in time

A cap per radian and a cap per unit time are different hypotheses.
We derive a conversion on an initial arc. The conclusion in the final
theorem is sufficient for negative energy. Sharpness pertains to the
separate angular theorem.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {T F K : ℝ} {θ r q p : ℝ → ℝ}

lemma Newton.restrict (n : Newton T θ q r p) {t : ℝ} (ht : t ≤ T) : Newton t θ q r p :=
  ⟨n.turn.restrict ht, n.cr.mono (Icc_subset_Icc_right ht), n.cp.mono (Icc_subset_Icc_right ht),
    fun _ hu => n.positive _ (Icc_subset_Icc_right ht hu),n.r0,n.p0,
    fun _ hu => n.dr _ (Ioo_subset_Ioo_right ht hu),fun _ hu => n.dp _ (Ioo_subset_Ioo_right ht hu)⟩

/-- While the angle is at most π, loss cannot make the planet move
inside its original radius. -/
lemma Newton.inverse_upper (n : Newton T θ q r p) (d : Capped T F id q)
    (ht : 0 ≤ T) (hw : θ T ≤ π) : (r T)⁻¹ ≤ 1 := by
  let G := component (θ T) θ (fun t => (r t)⁻¹ - 1) p
  let v := fun t => (r t)⁻¹ ^ 2
  have hc : ContinuousOn G (Icc 0 T) := n.motion.component_cont n.turn (θ T)
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun t => -G t) (-(v s * q s * sin (θ s - θ T))) s :=
    (n.motion.component_deriv n.turn (θ T) s hs).neg
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : 0 ≤ -(v s * q s * sin (θ s - θ T)) := by
    obtain ⟨hl,hu⟩ := n.turn.range (Ioo_subset_Icc_self hs)
    have hq := ((d.restrict hs.2.le).total (unit_sweep s) hs.1.le).1
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) hq)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))
  have hh := rising hc.neg he hd (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simpa [G,component,n.r0,n.p0] using hh

lemma Newton.slow (n : Newton T θ q r p) (d : Capped T F id q)
    (hw : θ T ≤ π) : MonotoneOn (fun s => s - θ s) (Icc 0 T) := by
  apply rising (g := fun s => 1 - (r s)⁻¹ ^ 2) (continuousOn_id.sub n.turn.cont)
    (fun s hs => (hasDerivAt_id' s).sub (n.turn.speed s hs))
  intro s hs
  have hr := inv_pos.mpr (n.positive s (Ioo_subset_Icc_self hs))
  have hh := (n.restrict hs.2.le).inverse_upper (d.restrict hs.2.le) hs.1.le
    ((n.turn.range (Ioo_subset_Icc_self hs)).2.trans hw)
  nlinarith

/-- The angular speed cannot outrun its initial value before time π. -/
lemma Newton.angle_le (n : Newton T θ q r p) (d : Capped T F id q)
    (ht : 0 ≤ T) (hT : T < π) : θ T ≤ T := by
  by_cases hw : θ T ≤ π
  · have hh := n.slow d hw (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    linarith [n.turn.start]
  have hπ : π ∈ Icc (θ 0) (θ T) := ⟨n.turn.start.trans_le pi_pos.le, (not_le.mp hw).le⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht n.turn.cont hπ
  have hh := (n.restrict hs.2).slow (d.restrict hs.2) he.le
    (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
  linarith [n.turn.start,hs.2]

/-- Comparison with the fastest permitted loss and the fastest possible
turn gives an elementary lower bound on inverse radius. -/
theorem Newton.inverse_lower (n : Newton T θ q r p) (d : Capped T F id q)
    (ht : 0 ≤ T) (hT : T < π) (hF : 0 ≤ F) :
    1 - F * (T - sin T) ≤ (r T)⁻¹ := by
  let v := fun s => (r s)⁻¹ ^ 2
  let g := component (θ T) θ (fun t => (r t)⁻¹ - 1) p
  let G := fun s => g s + F * s * cos (θ s - θ T) + F * sin (T - s)
  have cg : ContinuousOn g (Icc 0 T) := n.motion.component_cont n.turn (θ T)
  have cc := continuous_cos.comp_continuousOn (n.turn.cont.sub (continuousOn_const (c := θ T)))
  have hc : ContinuousOn G (Icc 0 T) := (cg.add ((continuousOn_id.const_mul F).mul cc)).add
    ((continuous_sin.comp_continuousOn ((continuousOn_const (c := T)).sub continuousOn_id)).const_mul F)
  let D := fun s => v s * ((q s - F * s) * sin (θ s - θ T)) +
    F * (cos (θ s - θ T) - cos (T - s))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt G (D s) s := by
    have dd := (n.turn.speed s hs).sub_const (θ T)
    convert ((n.motion.component_deriv n.turn (θ T) s hs).add
      (((hasDerivAt_id' s).const_mul F).mul dd.cos)).add
      ((((hasDerivAt_id' s).const_sub T).sin).const_mul F) using 1
    dsimp [D,v]
    ring
  have hw := (n.angle_le d ht hT).trans hT.le
  have hn (s : ℝ) (hs : s ∈ Ioo 0 T) : 0 ≤ D s := by
    have hq : q s ≤ F*s := ((d.restrict hs.2.le).total (unit_sweep s) hs.1.le).2
    obtain ⟨hl,hu⟩ := n.turn.range (Ioo_subset_Icc_self hs)
    have hslow := n.slow d hw (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr ht) hs.2.le
    have hcos := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hu)
      (show T - s ≤ π by linarith [hs.1]) (by linarith)
    rw [← cos_neg (θ T - θ s), neg_sub] at hcos
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))))
      (mul_nonneg hF (sub_nonneg.mpr hcos))
  have hh := rising hc hd hn (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp [G,g,component,n.r0,n.p0] at hh
  linarith

end OrbitLoss
