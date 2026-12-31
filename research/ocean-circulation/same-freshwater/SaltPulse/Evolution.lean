import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar equations with additive integrable forcing

Subtracting the forcing primitive yields a continuous differential equation.
The proof gives existence for bounded Lipschitz drifts and uniqueness without
a bound on the derivative of the external input.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory
open scoped NNReal

/-- Solutions satisfy the differential equation almost everywhere.
All predicates concern the specified window only. -/
structure Evolution (F : ℝ → ℝ) (i T : ℝ) (q x : ℝ → ℝ) : Prop where
  start : x 0 = i
  ac : AbsolutelyContinuousOnInterval x 0 T
  ode : ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt x (F (x t) + q t) t

/-- A measurable input enters additively. Subtracting its cumulative
exposure leaves a differential equation continuous in time. -/
def dose (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, q s

private def corrected (F q : ℝ → ℝ) (t u : ℝ) : ℝ := F (u + dose q t)

variable {T i : ℝ} {F q x : ℝ → ℝ} {K M : ℝ≥0}

theorem dose_ac (hq : IntervalIntegrable q volume 0 T) :
    AbsolutelyContinuousOnInterval (dose q) 0 T :=
  hq.absolutelyContinuousOnInterval_intervalIntegral (by simp)

private theorem corrected_lip (lip : LipschitzWith K F) (q : ℝ → ℝ) (t : ℝ) :
    LipschitzWith K (corrected F q t) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [corrected,dist_add_right] using lip.dist_le_mul (u + dose q t) (v + dose q t)

private theorem existence (i : ℝ) (lip : LipschitzWith K F) (cap : ∀ u, ‖F u‖ ≤ (M:ℝ))
    (hT : 0 ≤ T) (hq : IntervalIntegrable q volume 0 T) :
    ∃ x, Evolution F i T q x := by
  have hc : ContinuousOn (dose q) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using (dose_ac hq).continuousOn
  let a : ℝ≥0 := ⟨(M:ℝ)*T,by positivity⟩
  have hp : IsPicardLindelof (corrected F q) (⟨0,le_rfl,hT⟩ : Icc (0:ℝ) T)
      i a 0 M K := by
    refine ⟨fun t _ => (corrected_lip lip q t).lipschitzOnWith,?_,?_,?_⟩
    · exact fun u _ => lip.continuous.comp_continuousOn (continuousOn_const.add hc)
    · intro t _ u _
      exact cap _
    · change (M:ℝ) * max (T-0) (0-0) ≤ (M:ℝ)*T - 0
      simp [max_eq_left hT]
  obtain ⟨y,h0,dy⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have yc : ContinuousOn y (Icc 0 T) := HasDerivWithinAt.continuousOn dy
  let f := fun t => corrected F q t (y t)
  have fc : ContinuousOn f (Icc 0 T) := lip.continuous.comp_continuousOn (yc.add hc)
  have fi : IntervalIntegrable f volume 0 T := fc.intervalIntegrable_of_Icc hT
  have ay : AbsolutelyContinuousOnInterval y 0 T := by
    have ac₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => y 0) 0 T :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    apply (ac₀.add (dose_ac fi)).congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    have H : ∫ s in (0:ℝ)..t, f s = y t - y 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (yc.mono (Icc_subset_Icc_right ht.2))
        (fun s hs => (dy s ⟨hs.1.le,hs.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        ((fc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    change y 0 + (∫ s in (0:ℝ)..t, f s) = y t
    rw [H,add_sub_cancel]
  refine ⟨y + dose q,?_,ay.add (dose_ac hq),?_⟩
  · change y 0 + dose q 0 = i
    rw [dose,intervalIntegral.integral_same,add_zero]
    exact h0
  · have ha : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have hb : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff]
    filter_upwards [hq.ae_hasDerivAt_integral,ha,hb] with t hu hn hm ht
    have y' := (dy t ht).hasDerivAt (Icc_mem_nhds (ht.1.lt_of_ne hn.symm) (ht.2.lt_of_ne hm))
    exact y'.add (hu (by rwa [uIcc_of_le hT]) 0 (by simp))

theorem Evolution.increment (h : Evolution F i T q x) {u v : ℝ} (hu : u ∈ Icc 0 T)
    (hv : v ∈ Icc 0 T) :
    x v - x u = ∫ t in u..v, F (x t) + q t := by
  have H := uIcc_subset_Icc hu hv
  rw [← (h.ac.mono (by rw [uIcc_of_le (hu.1.trans hu.2)]; exact H)).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h.ode] with t ht ht'
  exact (ht (H (uIoc_subset_uIcc ht'))).deriv

private theorem solution_corrected (fc : Continuous F) (hT : 0 ≤ T) (hq : IntervalIntegrable q volume 0 T)
    (h : Evolution F i T q x) :
    ContinuousOn (x - dose q) (Icc 0 T) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (x - dose q)
      (corrected F q t ((x - dose q) t)) (Ici t) t := by
  have hc : ContinuousOn (dose q) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using (dose_ac hq).continuousOn
  have xc : ContinuousOn x (Icc 0 T) := by simpa only [uIcc_of_le hT] using h.ac.continuousOn
  have yc := xc.sub hc
  have c : ContinuousOn (Function.uncurry (corrected F q)) (Icc 0 T ×ˢ univ) :=
    fc.comp_continuousOn (continuousOn_snd.add
      (hc.comp continuousOn_fst fun _ hp => hp.1))
  have start : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have eq : EqOn (x - dose q) (ODE.picard (corrected F q) 0 i (x - dose q)) (Icc 0 T) := by
    intro t ht
    have H := h.increment start ht
    have A : IntervalIntegrable (fun s => F (x s)) volume 0 t :=
      (fc.comp_continuousOn (xc.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have B := hq.mono_set (c:=0) (d:=t)
      (by rw [uIcc_of_le hT]; exact uIcc_subset_Icc start ht)
    rw [intervalIntegral.integral_add A B,h.start] at H
    simp only [ODE.picard,corrected,Pi.sub_apply,sub_add_cancel,dose]
    linarith
  refine ⟨yc,?_⟩
  intro t ht
  have J := Ico_subset_Icc_self ht
  have P := ODE.hasDerivWithinAt_picard_Icc start c yc (fun _ _ => mem_univ _) i J
  exact (P.congr_of_mem eq J).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

theorem Evolution.agree (lip : LipschitzWith K F) (hT : 0 ≤ T)
    (hq : IntervalIntegrable q volume 0 T) {u v : ℝ → ℝ}
    (hu : Evolution F i T q u) (hv : Evolution F i T q v) : EqOn u v (Icc 0 T) := by
  obtain ⟨uc,ud⟩ := solution_corrected lip.continuous hT hq hu
  obtain ⟨vc,vd⟩ := solution_corrected lip.continuous hT hq hv
  have H := ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ)
    (fun t _ => (corrected_lip lip q t).lipschitzOnWith)
    uc ud (fun _ _ => mem_univ _) vc vd (fun _ _ => mem_univ _)
    (by simp only [Pi.sub_apply,hu.start,hv.start])
  intro t ht
  exact sub_left_inj.mp (H ht)

theorem solve (i : ℝ) (lip : LipschitzWith K F) (cap : ∀ u, ‖F u‖ ≤ (M:ℝ))
    (hT : 0 ≤ T) (hq : IntervalIntegrable q volume 0 T) :
    ∃ x, Evolution F i T q x ∧ ∀ y, Evolution F i T q y → EqOn x y (Icc 0 T) := by
  obtain ⟨u,hu⟩ := existence i lip cap hT hq
  exact ⟨u,hu,fun _ hv => Evolution.agree lip hT hq hu hv⟩

end SaltPulse
