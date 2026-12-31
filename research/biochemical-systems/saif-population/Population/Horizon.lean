import Population.Family

/-! # Measurements through the entire model horizon

During the mismatch between capacity changes, bounded rates give a
linear bound in the switch-time difference. After both changes a
common Lipschitz bound and Grönwall's inequality propagate it.
Only finiteness of the constant is needed here.
-/

namespace Population
open SAIF Sampling Set Real
open scoped NNReal
noncomputable section

private theorem speed {l r L t : ℝ} {M : ℝ≥0} {X : ℝ → State}
    (sol : solves L l r X) (box : ∀ s ∈ Icc l r, physical L (X s))
    (cap : ∀ p : State, ‖field L (clip L p)‖ ≤ (M : ℝ)) (ht : t ∈ Icc l r) :
    dist (X t) (X l) ≤ M * (t-l) := by
  rw [dist_eq_norm]
  refine norm_image_sub_le_of_norm_deriv_le_segment' sol ?_ _ ht
  intro u hu
  simpa only [clip_id (box u (Ico_subset_Icc_self hu))] using cap (X u)

private theorem separate {a b t : ℝ} {M N : ℝ≥0}
    (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
    (ht : t ∈ Icc a b)
    (low : ∀ p : State, ‖field 0 (clip 0 p)‖ ≤ (M : ℝ))
    (high : ∀ p : State, ‖field 2 (clip 2 p)‖ ≤ (N : ℝ)) :
    dist (path a t) (path b t) ≤ ((M : ℝ)+N) * (b-a) := by
  have p : Pair a b (path a) (path b) := ⟨ha,hb,path_valid ha,path_valid hb,ht.1.trans ht.2⟩
  have same := p.sharedStart (right_mem_Icc.mpr ha.1)
  have s := Icc_subset_Icc ha.1 (le_refl b)
  have slow := speed (X := path b) (L := 0)
    (fun u hu => (p.hy.run.left u (s hu)).mono s) (fun u hu => p.hy.before u (s hu)) low ht
  have fast := speed p.hx.run.right p.hx.after high
    (show t ∈ Icc a (100 : ℝ) from ⟨ht.1,ht.2.trans hb.2⟩)
  rw [same] at fast
  refine (dist_triangle_right _ _ (path b a)).trans ?_
  rw [add_mul, add_comm ((M : ℝ) * (b-a))]
  exact add_le_add (fast.trans (mul_le_mul_of_nonneg_left (show t-a ≤ b-a by linarith only [ht.2]) N.2))
    (slow.trans (mul_le_mul_of_nonneg_left (show t-a ≤ b-a by linarith only [ht.2]) M.2))

private theorem follow {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 100) (ab : a ≤ b) :
    ContinuousOn (path a) (Icc b 100) ∧ ∀ t ∈ Ico b (100 : ℝ),
      HasDerivWithinAt (path a) (field 2 (clip 2 (path a t))) (Ici t) t := by
  have run := path_valid ha
  have sub : Icc b (100 : ℝ) ⊆ Icc a 100 := Icc_subset_Icc ab le_rfl
  refine ⟨run.run.right.continuous.mono sub, ?_⟩
  intro t ht
  have mem := sub (Ico_subset_Icc_self ht)
  rw [clip_id (run.after _ mem)]
  exact ((run.run.right t mem).mono sub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Uniform in measurement time, with an intentionally unevaluated
finite constant. This is a continuity argument. -/
theorem path_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ a ∈ Icc (0 : ℝ) 100, ∀ b ∈ Icc (0 : ℝ) 100,
      ∀ t ∈ Icc (0 : ℝ) 100, dist (path a t) (path b t) ≤ B * |a-b| := by
  obtain ⟨_, M, _, low⟩ := clipped_regular (L := 0) le_rfl
  obtain ⟨K, N, lip, high⟩ := clipped_regular (L := 2) (by norm_num)
  let A := (M:ℝ)+N
  let B := A * exp ((K:ℝ)*100) + 1
  have nn : 0 ≤ A := by unfold A; positivity
  have bp : 0 < B := by unfold B; positivity
  have ordered (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 100) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 100)
      (ab : a ≤ b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 100) :
      dist (path a t) (path b t) ≤ B * (b-a) := by
    have span := sub_nonneg.mpr ab
    rcases le_total t a with before | after
    · have p : Pair a b (path a) (path b) := ⟨ha,hb,path_valid ha,path_valid hb,ab⟩
      rw [p.sharedStart ⟨ht.1,before⟩, dist_self]
      exact mul_nonneg bp.le span
    rcases le_total t b with during | later
    · refine (separate ha hb ⟨after,during⟩ low high).trans (mul_le_mul_of_nonneg_right ?_ span)
      change A ≤ B
      unfold B
      have ex : 1 ≤ exp ((K:ℝ)*100) := one_le_exp_iff.mpr (by positivity)
      linarith only [mul_le_mul_of_nonneg_left ex nn]
    have x := follow ha ab
    have y := follow hb le_rfl
    have bound := dist_le_of_trajectories_ODE
      (v := fun _ p => field 2 (clip 2 p)) (K := K) (fun _ => lip)
      x.1 x.2 y.1 y.2 (separate ha hb (right_mem_Icc.mpr ab) low high) t ⟨later,ht.2⟩
    have ex : exp ((K:ℝ)*(t-b)) ≤ exp ((K:ℝ)*100) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [ht.2,hb.1]) K.2)
    change dist _ _ ≤ A * (b-a) * exp _ at bound
    unfold B
    linarith only [bound, span, mul_le_mul_of_nonneg_left ex (mul_nonneg nn span)]
  refine ⟨B, bp, ?_⟩
  intro a ha b hb t ht
  rcases le_total a b with ab | ba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ab)]
    exact ordered a ha b hb ab t ht
  rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr ba)]
  exact ordered b hb a ha ba t ht

theorem trajectory_continuous {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 100) :
    ContinuousOn (fun a => path a t) (Icc (0 : ℝ) 100) := by
  obtain ⟨B, bp, bound⟩ := path_bound
  rw [Metric.continuousOn_iff]
  intro a ha ε ep
  refine ⟨ε/B, by positivity, ?_⟩
  intro b hb h
  rw [Real.dist_eq] at h
  exact (bound _ hb _ ha _ ht).trans_lt ((lt_div_iff₀' bp).mp h)

theorem measured {t : ℝ} (β : ℝ) (ht : t ∈ Icc (0 : ℝ) 100) :
    ContinuousOn (report β t) (Icc (0 : ℝ) 100) := by
  have coord (i : Fin 5) : ContinuousOn (fun a => path a t i) (Icc (0 : ℝ) 100) :=
    (continuous_apply i).comp_continuousOn (trajectory_continuous ht)
  exact (coord 1).add (continuousOn_const.mul (coord 4))

/-- Reading times can precede, equal or follow T. Each coordinate
can use its own known bound-to-free reporting ratio. -/
theorem reporter_moments {l c T ε : ℝ} (w : Crossing l c T) {n : ℕ}
    (β t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 100) (ep : 0 < ε) :
    ∃ p q : Mix, OnSides l c T (n+n*n) p q ∧
      (∀ i, p.mean (report (β i) (t i)) = q.mean (report (β i) (t i))) ∧
      (∀ i j, p.mean (fun u => report (β i) (t i) u * report (β j) (t j) u) =
        q.mean (fun u => report (β i) (t i) u * report (β j) (t j) u)) ∧
      (∀ i, p.variance (report (β i) (t i)) = q.variance (report (β i) (t i))) ∧
      1-ε < q.mean (tracking T) - p.mean (tracking T) :=
  w.moments (fun i => report (β i) (t i)) (fun i =>
    ((measured _ (ht i)).mono w.sub).continuousAt (Icc_mem_nhds w.left w.right)) ep

end
end Population
