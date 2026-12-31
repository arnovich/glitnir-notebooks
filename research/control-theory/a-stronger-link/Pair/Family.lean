import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Pair.Orbit

/-! # A continuous family of finite shots

Use a smooth cutoff equal to one on a ball containing the required sphere.
All trajectories starting at the seeds stay on that sphere, so the resulting
solutions and their reflections obey the original polynomial equations. -/
namespace Chain.Shoot
open Metric Set
noncomputable section

/-- A shot indexed by its initial value of R at the midpoint. -/
structure Shot (K T r h v : ℝ) (w : ℝ → Point) : Prop where
  center : w 0 = seed r h v
  orbit : Orbit K T w
  sphere : ∀ t ∈ Icc (-T) T, radius (w t) = r^2+h^2
  symmetric : ∀ t ∈ Icc (-T) T, w (-t) = mirror (w t)

variable {T r h : ℝ}

private theorem in_ball {x : Point} (hx : radius x = r^2+h^2) :
    x ∈ closedBall (0 : Point) (r^2+h^2+1) := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have b : (x i)^2 ≤ r^2+h^2 := by
    unfold radius at hx
    fin_cases i <;> linarith! only [hx,sq_nonneg (x 0),sq_nonneg (x 1),
      sq_nonneg (x 2),sq_nonneg (x 3)]
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [b, sq_nonneg (x i-1),sq_nonneg (x i+1),sq_nonneg (x i)]

private theorem seed_cont (r h : ℝ) : Continuous (seed r h) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [seed] <;> fun_prop

private theorem field_smooth (K : ℝ) : ContDiff ℝ 1 (field K) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field] <;> fun_prop

private theorem parity {K v : ℝ} {w : ℝ → Point} (ht : 0 < T)
    (hw : Orbit K T w) (hc : w 0 = seed r h v)
    (hs : ∀ t ∈ Icc (-T) T, radius (w t) = r^2+h^2) :
    ∀ t ∈ Icc (-T) T, w (-t) = mirror (w t) := by
  let z := fun t => mirror (w (-t))
  have hz : Orbit K T z := hw.reflect
  let B := closedBall (0 : Point) (r^2+h^2+1)
  obtain ⟨L,hL⟩ := (field_smooth K).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Point) (r^2+h^2+1)) (isCompact_closedBall _ _)
  have he : EqOn w z (Icc (-T) T) := by
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => field K) (s := fun _ => B)
      (fun _ _ => hL) (t₀ := 0) ⟨neg_neg_of_pos ht,ht⟩
      (fun t h => (hw t h).continuousWithinAt)
      (fun t h => (hw t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2))
      (fun t h => in_ball (hs t (Ioo_subset_Icc_self h)))
      (fun t h => (hz t h).continuousWithinAt)
      (fun t h => (hz t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2))
      (fun t h => in_ball ((mirror_radius _).trans (hs _ (reverse_time T
        (Ioo_subset_Icc_self h))))) ?_
    simp only [z,neg_zero,hc,seed_mirror]
  intro t h
  simpa only [z,neg_neg] using he (reverse_time T h)

/-- Continuous dependence on the midpoint suffices. No limiting flow
at infinite time or compactness of the entire control set is used. -/
theorem family (K r h : ℝ) (ht : 0 < T) :
    ∃ w : ℝ → ℝ → Point, (∀ v ∈ Icc 0 r, Shot K T r h v (w v)) ∧
      ContinuousOn (fun v => w v T 0) (Icc 0 r) := by
  let R : NNReal := ⟨r^2+h^2+1,by positivity⟩
  let β : ContDiffBump (0 : Point) :=
    ⟨r^2+h^2+1,r^2+h^2+2,by positivity,by linarith⟩
  let f : Point → Point := (β : Point → ℝ) • field K
  have hc : ContDiff ℝ 1 f := β.contDiff.smul (field_smooth K)
  have hs : HasCompactSupport f := β.hasCompactSupport.smul_right
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc.continuous
  let U : NNReal := ⟨M,(norm_nonneg _).trans (hM 0)⟩
  let Δ : NNReal := ⟨T,ht.le⟩
  have t0 : (0 : ℝ) ∈ Icc (-T) T := ⟨(neg_neg_of_pos ht).le,ht.le⟩
  have pl : IsPicardLindelof (fun _ => f) (tmin := -T) (tmax := T)
      ⟨0,t0⟩ 0 (R+U*Δ) R U L := by
    refine ⟨fun _ _ => hL.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ => hM x, ?_⟩
    simp [Δ]
    exact le_rfl
  obtain ⟨α,hα,hcont⟩ := pl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have inside (v : ℝ) (hv : v ∈ Icc 0 r) : seed r h v ∈ closedBall (0 : Point) R :=
    in_ball (seed_radius hv h)
  let w := fun v t => α (seed r h v,t)
  refine ⟨w, ?_, ?_⟩
  · intro v hv
    obtain ⟨h0,hw⟩ := hα _ (inside _ hv)
    have hrad (t : ℝ) (ht' : t ∈ Icc (-T) T) : radius (w v t) = r^2+h^2 := by
      have hh := fixed_radius (w := w v) (K := K) (u := fun x => β (w v x)) hw t0 ht'
      rw [show w v 0 = seed r h v from h0,seed_radius hv h] at hh
      exact hh
    have H : Orbit K T (w v) := by
      intro t ht'
      refine (hw t ht').congr_deriv ?_
      change β (w v t) • field K (w v t) = _
      rw [β.one_of_mem_closedBall (in_ball (hrad t ht')),one_smul]
    exact ⟨h0,H,hrad,parity ht H h0 hrad⟩
  · have hh : ContinuousOn (fun v => w v T) (Icc 0 r) :=
      hcont.comp ((seed_cont r h).prodMk continuous_const).continuousOn
        (fun v hv => ⟨inside v hv, right_mem_Icc.mpr (neg_le_self ht.le)⟩)
    exact (continuous_apply 0).comp_continuousOn hh

end
end Chain.Shoot
