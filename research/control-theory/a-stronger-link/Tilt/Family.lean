import Tilt.Model

/-! # Global solutions continuous in the offset

Solve with a compactly supported field on arbitrary finite windows.
The conserved shell keeps the cutoff identically one. Uniqueness
identifies the solutions on overlaps. -/
namespace Chain.Tilt
open Set Metric Filter
noncomputable section

variable {T t d : ℝ} {e : Point} {w v : Path}

def Window (d : ℝ) (e : Point) (T : ℝ) (w : Path) : Prop :=
  w 0 = e ∧ ∀ t ∈ Icc (-T) T, HasDerivWithinAt w (field d (w t)) (Icc (-T) T) t

private theorem smooth (d : ℝ) : ContDiff ℝ 1 (field d) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field] <;> fun_prop

private theorem seed_cont : Continuous seed := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [seed] <;> fun_prop

private theorem local_family (hd : Small d) (ht : 0 < T) :
    ∃ a : Point → Path, (∀ e ∈ good, Window d e T (a e)) ∧
      ∀ t ∈ Icc (-T) T, ContinuousOn (fun e => a e t) good := by
  let R : NNReal := 10
  let β : ContDiffBump (0 : Point) := ⟨10,11,by norm_num,by norm_num⟩
  let f : Point → Point := (β : Point → ℝ) • field d
  have hc : ContDiff ℝ 1 f := β.contDiff.smul (smooth d)
  have hs : HasCompactSupport f := β.hasCompactSupport.smul_right
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc.continuous
  let B : NNReal := ⟨M,(norm_nonneg _).trans (hM 0)⟩
  let Δ : NNReal := ⟨T,ht.le⟩
  have t0 : (0 : ℝ) ∈ Icc (-T) T := ⟨(neg_neg_of_pos ht).le,ht.le⟩
  have pl : IsPicardLindelof (fun _ => f) (tmin := -T) (tmax := T)
      ⟨0,t0⟩ 0 (R+B*Δ) R B L := by
    refine ⟨fun _ _ => hL.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ => hM x, ?_⟩
    simp [Δ]
    exact le_rfl
  obtain ⟨α,hα,hcont⟩ := pl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have inside (e : Point) (he : e ∈ good) : e ∈ closedBall (0 : Point) R := by
    simpa [R] using shell_bound hd he (z := e) rfl
  let a := fun e t => α (e,t)
  refine ⟨a,?_,?_⟩
  · intro e he
    obtain ⟨h0,hw⟩ := hα _ (inside _ he)
    refine ⟨h0,?_⟩
    intro t ht'
    have h := shell_fixed (w := a e) (d := d) (u := fun x => β (a e x)) hw ht' t0
    rw [show a e 0 = e from h0] at h
    refine (hw t ht').congr_deriv ?_
    change β (a e t) • field d (a e t) = _
    rw [β.one_of_mem_closedBall (shell_bound hd he h),one_smul]
  · intro t ht'
    exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun e he => ⟨inside e he,ht'⟩)

private theorem Window.bound (hw : Window d e T w) (hd : Small d) (he : e ∈ good)
    (ht : t ∈ Icc (-T) T) : w t ∈ closedBall (0 : Point) 10 := by
  have h0 : (0:ℝ) ∈ Icc (-T) T := by constructor <;> linarith only [ht.1,ht.2]
  apply shell_bound hd he
  rw [← hw.1]
  apply shell_fixed (d := d) (u := fun _ => 1) _ ht h0
  simpa only [one_smul] using hw.2

private theorem Window.agree {A B : ℝ} (hw : Window d e A w) (hv : Window d e B v)
    (hd : Small d) (he : e ∈ good) (ha : |t| ≤ A) (hb : |t| ≤ B) : w t = v t := by
  let I := Icc (-|t|) |t|
  rcases eq_or_ne t 0 with rfl | hn
  · exact hw.1.trans hv.1.symm
  have t0 : (0 : ℝ) ∈ Ioo (-|t|) |t| := ⟨neg_neg_of_pos (abs_pos.mpr hn),abs_pos.mpr hn⟩
  have subA : I ⊆ Icc (-A) A := Icc_subset_Icc (neg_le_neg ha) ha
  have subB : I ⊆ Icc (-B) B := Icc_subset_Icc (neg_le_neg hb) hb
  obtain ⟨L,hL⟩ := (smooth d).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Point) 10) (isCompact_closedBall _ _)
  have same : EqOn w v I := by
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => field d)
      (s := fun _ => closedBall (0 : Point) 10) (fun _ _ => hL) (t₀ := 0) t0
      (fun x hx => ((hw.2 x (subA hx)).mono subA).continuousWithinAt)
      (fun x hx => ((hw.2 x (subA (Ioo_subset_Icc_self hx))).mono subA).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2))
      (fun _ hx => hw.bound hd he (subA (Ioo_subset_Icc_self hx)))
      (fun x hx => ((hv.2 x (subB hx)).mono subB).continuousWithinAt)
      (fun x hx => ((hv.2 x (subB (Ioo_subset_Icc_self hx))).mono subB).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2))
      (fun _ hx => hv.bound hd he (subB (Ioo_subset_Icc_self hx))) (hw.1.trans hv.1.symm)
  exact same (abs_le.mp le_rfl)

theorem flows (hd : Small d) :
    ∃ a : Point → Path, (∀ e ∈ good, a e 0 = e ∧ Orbit d (marker e) (a e)) ∧
      ∀ t, ContinuousOn (fun e => a e t) good := by
  choose α hα hc using fun T (ht : 0 < T) => local_family hd ht
  let a := fun e t => α (|t|+1) (by positivity) e t
  have fit (e : Point) (he : e ∈ good) (T : ℝ) (ht : 0 < T) :
      EqOn (a e) (α T ht e) (Icc (-T) T) := by
    intro x hx
    exact (hα (|x|+1) (by positivity) e he).agree (hα T ht e he) hd he
      (by linarith) (abs_le.mpr hx)
  refine ⟨a,?_,?_⟩
  · intro e he
    have init : a e 0 = e := (hα _ _ e he).1
    refine ⟨init,⟨by rwa [init],congrArg marker init,?_⟩⟩
    intro t
    let T := |t|+1
    have ht : 0 < T := by unfold T; positivity
    have h : t ∈ Ioo (-T) T := abs_lt.mp (by unfold T; linarith)
    have near := Icc_mem_nhds h.1 h.2
    have eq := fit _ he _ ht
    rw [eq (Ioo_subset_Icc_self h)]
    exact (((hα T ht e he).2 t (Ioo_subset_Icc_self h)).hasDerivAt near).congr_of_eventuallyEq
      (eq.eventuallyEq_of_mem near)
  · intro t
    exact hc (|t|+1) (by positivity) t (abs_le.mp (by linarith))

theorem family (hd : Small d) :
    ∃ a : ℝ → Path, (∀ e ∈ seeds, Orbit d e (a e)) ∧
      ∀ t, ContinuousOn (fun e => a e t) seeds := by
  obtain ⟨a,h,hc⟩ := flows hd
  refine ⟨fun e => a (seed e),?_,?_⟩
  · intro e he
    simpa [show marker (seed e) = e by simp [marker,seed]] using (h _ (seed_good he)).2
  · intro t
    exact (hc t).comp seed_cont.continuousOn (fun _ he => seed_good he)

end
end Chain.Tilt
