import LongWind.Clock

/-! Any physical solution solves the bounded equation on a fixed ball.
Use Gronwall on interior subintervals, then let the initial point
approach zero. No endpoint derivatives are assumed. -/

noncomputable section
namespace LongWind
open OrbitLoss Set Real Metric

variable {T F : ℝ} {q θ r p φ R P : ℝ → ℝ} {X Y : ℝ → ℝ × ℝ}

def pair (r p : ℝ → ℝ) (t : ℝ) := ((r t)⁻¹-1,p t)

structure Solution (T : ℝ) (q : ℝ → ℝ) (X : ℝ → ℝ × ℝ) : Prop where
  cont : ContinuousOn X (Icc 0 T)
  zero : X 0 = 0
  inside : ∀ t ∈ Icc 0 T, X t ∈ closedBall 0 1
  ode : ∀ t ∈ Ioo 0 T, HasDerivAt X (field q t (X t)) t

lemma newton_solution (d : Law T q) (n : Newton T θ q r p) :
    Solution T q (pair r p) := by
  have bounds (t : ℝ) (hs : t ∈ Icc 0 T) :
      -1 ≤ (r t)⁻¹-1 ∧ (r t)⁻¹-1 ≤ 0 ∧ |p t| ≤ 1 := by
    obtain ⟨_,hy,hp⟩ := strip (n.motion.restrict hs.2) (n.turn.restrict hs.2) (d.restrict hs) hs.1
    exact ⟨by linarith [inv_pos.mpr (n.positive t hs)],hy,hp.trans (d.bounds hs).2⟩
  refine ⟨n.motion.cy.prodMk n.cp,by simp [pair,n.r0,n.p0],?_,?_⟩
  · intro t h
    obtain ⟨hl,hu,hp⟩ := bounds t h
    rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs,max_le_iff]
    exact ⟨abs_le.mpr ⟨hl,by dsimp [pair]; linarith⟩,hp⟩
  intro t h
  obtain ⟨hl,hu,hp⟩ := bounds t (Ioo_subset_Icc_self h)
  have he := physical_rate hl hu hp
  rw [show 1+((r t)⁻¹-1) = (r t)⁻¹ by ring] at he
  have hh := (n.motion.dy t h).prodMk (n.motion.dp t h)
  unfold field
  simp only [pair,he]
  exact hh

lemma Solution.agree (d : Law T q) (x : Solution T q X) (y : Solution T q Y) :
    EqOn X Y (Icc 0 T) := by
  intro t h
  rcases h.1.eq_or_lt with he|he
  · rw [← he,x.zero,y.zero]
  let K : NNReal := ⟨1+3*((1:ℝ)+1),by norm_num⟩
  have ho : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right h.2
  have step (s : ℝ) (hs : s ∈ Ioc 0 t) :
      dist (X t) (Y t) ≤ dist (X s) (Y s)*exp (K*(t-s)) := by
    have hu : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1.le h.2
    have hi : Ico s t ⊆ Ioo 0 T := fun _ hz => ⟨hs.1.trans_le hz.1,hz.2.trans_le h.2⟩
    exact dist_le_of_trajectories_ODE_of_mem (s := fun _ => closedBall 0 1)
      (K := K) (v := field q)
      (fun z hz => field_lip zero_le_one (d.bounds (Ioo_subset_Icc_self (hi hz))))
      (x.cont.mono hu) (fun z hz => (x.ode z (hi hz)).hasDerivWithinAt)
      (fun z hz => x.inside z (Ioo_subset_Icc_self (hi hz)))
      (y.cont.mono hu) (fun z hz => (y.ode z (hi hz)).hasDerivWithinAt)
      (fun z hz => y.inside z (Ioo_subset_Icc_self (hi hz))) le_rfl t (right_mem_Icc.mpr hs.2)
  have hs : 0 ∈ closure (Ioc 0 t) := by
    rw [closure_Ioc he.ne]
    exact left_mem_Icc.mpr he.le
  have hc : ContinuousOn (fun s => dist (X s) (Y s)*exp (K*(t-s))) (Icc 0 T) :=
    (continuous_dist.comp_continuousOn (x.cont.prodMk y.cont)).mul
      (continuous_exp.comp_continuousOn (continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id)))
  have ht := ContinuousWithinAt.closure_le hs continuousWithinAt_const
    ((hc _ (left_mem_Icc.mpr (he.le.trans h.2))).mono (Ioc_subset_Icc_self.trans ho)) step
  simpa [x.zero,y.zero] using ht

theorem unique (ht : 0 ≤ T) (d : Law T q) (n : Newton T θ q r p) (m : Newton T φ q R P) :
    EqOn θ φ (Icc 0 T) ∧ EqOn r R (Icc 0 T) ∧ EqOn p P (Icc 0 T) := by
  have hh := Solution.agree d (newton_solution d n) (newton_solution d m)
  have hr : EqOn r R (Icc 0 T) := by
    intro t h
    simpa [pair] using congrArg Prod.fst (hh h)
  have dp : EqOn p P (Icc 0 T) := fun _ h => congrArg Prod.snd (hh h)
  refine ⟨?_,hr,dp⟩
  have dz (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt (fun s => θ s - φ s) 0 t := by
    simpa only [hr (Ioo_subset_Icc_self h),sub_self] using! (n.turn.speed t h).sub (m.turn.speed t h)
  intro t h
  have hu := rising (g := fun _ => 0) (n.turn.cont.sub m.turn.cont) dz (fun _ _ => le_rfl)
    (left_mem_Icc.mpr ht) h h.1
  have hl := rising (g := fun _ => 0) (n.turn.cont.sub m.turn.cont).neg
    (fun s hs => by simpa only [neg_zero] using! (dz s hs).neg) (fun _ _ => le_rfl)
    (left_mem_Icc.mpr ht) h h.1
  simp [n.turn.start,m.turn.start] at hu hl
  linarith

theorem well_posed (ht : 0 ≤ T) (hf : 0 ≤ F) (d : Capped T F id q) (he : q T ≤ 1) :
    ∃ θ r p, Newton T θ q r p ∧ ∀ φ R P, Newton T φ q R P →
      EqOn θ φ (Icc 0 T) ∧ EqOn r R (Icc 0 T) ∧ EqOn p P (Icc 0 T) := by
  have a := of_cap hf d he
  obtain ⟨_,_,_,n⟩ := exists_motion ht a
  exact ⟨_,_,_,n,fun _ _ _ => unique ht a n⟩

end LongWind
