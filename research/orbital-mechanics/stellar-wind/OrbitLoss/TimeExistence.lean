import OrbitLoss.LocalFlow

/-! Any capped loss history in time with total loss below one gives a
positive-radius solution for at least a quarter of the original period,
provided the history is specified throughout that quarter. -/

noncomputable section
namespace OrbitLoss
open Set Real

variable {T F : ℝ} {θ v q y p : ℝ → ℝ}

/-- The two radial inequalities need only monotonicity of the driver. -/
lemma Motion.radial_strip (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T F id q) (ht : 0 ≤ T) (hw : θ T ≤ π/2) :
    -q T ≤ y T ∧ y T ≤ 0 := by
  let G := component (θ T) θ y p
  have hc : ContinuousOn G (Icc 0 T) := m.component_cont h (θ T)
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun t => -G t) (-(v s * q s * sin (θ s - θ T))) s :=
    (m.component_deriv h (θ T) s hs).neg
  have hsine (s : ℝ) (hs : s ∈ Ioo 0 T) : sin (θ s - θ T) ≤ 0 := by
    obtain ⟨hl,hu⟩ := h.range (Ioo_subset_Icc_self hs)
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [pi_pos])
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : 0 ≤ -(v s * q s * sin (θ s - θ T)) := by
    have hq := ((d.restrict hs.2.le).total (unit_sweep s) hs.1.le).1
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h.forward s hs) hq) (hsine s hs))
  have hh := rising hc.neg he hd (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hl := m.component_floor h ht (α := θ T) (c := q T) (fun s hs =>
    mul_nonneg_of_nonpos_of_nonpos
      (by linarith [(d.change hs.1.le hs.2.le le_rfl).1]) (hsine s hs))
  have hz := (h.range (right_mem_Icc.mpr ht)).1
  have hpos := mul_nonneg (d.total (unit_sweep T) ht).1
    (cos_nonneg_of_mem_Icc (x := θ T) ⟨by linarith [pi_pos],hw⟩)
  simp [component, G,m.y0,m.p0] at hh hl
  constructor <;> linarith

namespace Auxiliary

lemma sweep_exists (m : Motion T (speed ∘ y) q y p) (ht : 0 ≤ T) :
    ∃ θ, Sweep T θ (speed ∘ y) ∧ θ T ≤ T := by
  let θ := fun u => ∫ s in (0:ℝ)..u, speed (held ht y s)
  have hc := speed_cont.comp (held_cont ht m.cy)
  have hd (t : ℝ) (hs : t ∈ Ioo 0 T) : HasDerivAt θ (speed (y t)) t := by
    simpa only [θ,Function.comp_apply,held_eq ht y (Ioo_subset_Icc_self hs)] using primitive hc t
  have h : Sweep T θ (speed ∘ y) :=
    ⟨by simp [θ],fun t _ => (primitive hc t).continuousAt.continuousWithinAt,hd,
      fun t _ => (speed_bounds (y t)).1⟩
  have hh := rising (g := fun t => 1 - speed (y t)) (continuousOn_id.sub h.cont)
    (fun s hs => (hasDerivAt_id s).sub (hd s hs)) (fun s _ => sub_nonneg.mpr (speed_bounds _).2)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  refine ⟨θ,h,?_⟩
  change 0 - θ 0 ≤ T - θ T at hh
  linarith [h.start]

end Auxiliary

/-- Existence in physical time with the original force law. -/
theorem time_solution (ht : T ∈ Icc 0 (π/2)) (hF : 0 ≤ F) (d : Capped T F id q)
    (hq : q T < 1) : ∃ θ r p, Newton T θ q r p := by
  have hq' (t : ℝ) (hs : t ∈ Icc 0 T) : q t ∈ Icc 0 1 :=
    ⟨((d.restrict hs.2).total (unit_sweep t) hs.1).1,by linarith [(d.change hs.1 hs.2 le_rfl).1]⟩
  obtain ⟨y,p,m⟩ := Auxiliary.solve ht (d.continuous hF) hq'
  obtain ⟨θ,h,hw⟩ := Auxiliary.sweep_exists m ht.1
  have hy (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < 1 + y s ∧ y s ≤ 0 := by
    obtain ⟨hl,hu⟩ := (m.restrict hs.2).radial_strip (h.restrict hs.2) (d.restrict hs.2)
      hs.1 ((h.range hs).2.trans (hw.trans ht.2))
    exact ⟨by linarith [(d.change hs.1 hs.2 le_rfl).1],hu⟩
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) : (Auxiliary.speed ∘ y) s = (1 + y s)^2 := by
    obtain ⟨hl,hu⟩ := hy s (Ioo_subset_Icc_self hs)
    simp [Auxiliary.speed, abs_of_nonpos hu, max_eq_left hl.le]
  have h' : Sweep T θ (fun s => (1 + y s)^2) :=
    ⟨h.start,h.cont,fun s hs => by rw [← he s hs]; exact h.speed s hs,fun _ _ => sq_nonneg _⟩
  have m' : Motion T (fun s => (1 + y s)^2) q y p :=
    ⟨m.cy,m.cp,m.y0,m.p0,fun s hs => by rw [← he s hs]; exact m.dy s hs,
      fun s hs => by rw [← he s hs]; exact m.dp s hs⟩
  exact ⟨θ,_,p,m'.newton h' (fun s hs => (hy s hs).1)⟩

end OrbitLoss
