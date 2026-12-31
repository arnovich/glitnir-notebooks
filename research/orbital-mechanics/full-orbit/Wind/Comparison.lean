import Wind.Crossing

/-!
# A comparison between two interior times

In the coordinates X and Y, one has X'=Y/c². If Y' ≥ 0 whenever X > 0,
then (max(X,0))² Y is nondecreasing. When X starts and ends nonpositive,
this product must vanish identically, forcing max(X,0) to be constant.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

variable {T F δ s b : ℝ} {z u a r p q R P f : ℝ → ℝ}

lemma upper_deriv (x : ℝ) :
    HasDerivAt (fun t => (max t 0)^2) (2 * max x 0) x := by
  have hd (t : ℝ) : HasDerivAt (fun y => y^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  exact positive_part hd (by norm_num) x

lemma Difference.middle (d : Difference T δ z u a)
    (ht : T ∈ Icc 0 (π/2)) (hs : 0 ≤ s) (hb : b ≤ T)
    (h₁ : z s ≤ 0) (h₂ : z b ≤ 0)
    (h : ∀ t ∈ Ioo s b, 0 < X z t → 0 ≤ weight t * a t + 3*z t) :
    ∀ t ∈ Icc s b, z t ≤ 0 := by
  intro t htb
  have hsb := htb.1.trans htb.2
  have ci : Icc s b ⊆ Icc 0 T := Icc_subset_Icc hs hb
  have oi : Ioo s b ⊆ Ioo 0 T := Ioo_subset_Ioo hs hb
  let G := fun v => (max (X z v) 0)^2
  let g := fun v => 2 * max (X z v) 0 * (Y z u v / (weight v)^2)
  have hc : ContinuousOn G (Icc s b) :=
    (show Continuous (fun x : ℝ => (max x 0)^2) from continuous_iff_continuousAt.mpr
      fun x => (upper_deriv x).continuousAt).comp_continuousOn ((d.cx ht).mono ci)
  have hd (v : ℝ) (hv : v ∈ Ioo s b) : HasDerivAt G (g v) v :=
    (upper_deriv _).comp v (d.dx ht v (oi hv))
  let J := fun v => G v * Y z u v
  let j := fun v => g v * Y z u v + G v * (weight v*a v+3*z v)
  have hm : MonotoneOn J (Icc s b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := j) (convex_Icc s b)
      (hc.mul (d.cy.mono ci))
    · rw [interior_Icc]
      exact fun v hv => ((hd v hv).mul (d.dy v (oi hv))).hasDerivWithinAt
    rw [interior_Icc]
    intro v hv
    rcases le_or_gt (X z v) 0 with hx|hx
    · simp [j,G,g,max_eq_right hx]
    have hn : 0 ≤ g v * Y z u v := by
      rw [show g v * Y z u v = 2 * max (X z v) 0 * (Y z u v)^2 / (weight v)^2 by
        unfold g; ring]
      positivity
    exact add_nonneg hn (mul_nonneg (sq_nonneg _) (h v hv hx))
  have vl := left_mem_Icc.mpr hsb
  have vr := right_mem_Icc.mpr hsb
  have hl : G s = 0 := by
    have hh : X z s ≤ 0 := div_nonpos_of_nonpos_of_nonneg h₁ (weight_pos (in_window ht (ci vl))).le
    simp [G,max_eq_right hh]
  have hr : G b = 0 := by
    have hh : X z b ≤ 0 := div_nonpos_of_nonpos_of_nonneg h₂ (weight_pos (in_window ht (ci vr))).le
    simp [G,max_eq_right hh]
  have he (v : ℝ) (hv : v ∈ Ioo s b) : HasDerivAt G 0 v := by
    have hi := Ioo_subset_Icc_self hv
    have ha := hm vl hi hi.1
    have hk := hm hi vr hi.2
    simp only [J,hl,hr,zero_mul] at ha hk
    have hv' : g v = 0 := by
      rcases mul_eq_zero.mp (hk.antisymm ha) with h₃|h₃
      · have hy : max (X z v) 0 = 0 := sq_eq_zero_iff.mp h₃
        simp [g,hy]
      simp [g,h₃]
    exact hv' ▸ hd v hv
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htb.1
    (hc.mono (Icc_subset_Icc_right htb.2)) (f' := fun _ => 0)
    (fun v hv => he v (Ioo_subset_Ioo_right htb.2 hv)) intervalIntegrable_const
  have hz : G t = 0 := by simpa [hl] using hint.symm
  have hx : X z t ≤ 0 := (le_max_left _ _).trans (sq_eq_zero_iff.mp hz).le
  simpa using (div_le_iff₀ (weight_pos (in_window ht (ci htb)))).mp hx

/-- Two switches in the ordering of cumulative loss. The two exterior
intervals may overlap. The middle condition is then vacuous. -/
def Alternates (T : ℝ) (q f : ℝ → ℝ) : Prop :=
  ∃ s ∈ Icc 0 T, ∃ b ∈ Icc 0 T,
    (∀ t ∈ Icc 0 s, q t ≤ f t) ∧ (∀ t ∈ Icc s b, f t ≤ q t) ∧
    (∀ t ∈ Icc b T, q t ≤ f t)

theorem Track.sandwich (n : Track T F q r p) (m : Track T F f R P)
    (ht : T ∈ Icc 0 (π/2)) (hr : r T = R T) (hp : p T = P T)
    (alt : Alternates T q f) : ∀ t ∈ Icc 0 T, r t ≤ R t := by
  obtain ⟨s,hs,b,hb,h₁,h₂,h₃⟩ := alt
  have left (t : ℝ) (h : t ∈ Icc 0 s) : r t ≤ R t := by
    have hw : t ∈ Icc 0 T := ⟨h.1,h.2.trans hs.2⟩
    exact ((m.restrict hw).order (n.restrict hw) (in_window ht hw)
      (fun v hv => h₁ v ⟨hv.1,hv.2.trans h.2⟩)).1
  have right (t : ℝ) (h : t ∈ Icc b T) : r t ≤ R t :=
    (m.backwards n ht ⟨hb.1.trans h.1,h.2⟩
      (fun v hv => h₃ v ⟨h.1.trans hv.1,hv.2⟩) hr.symm hp.ge).1
  intro t h
  rcases le_total t s with ha|ha
  · exact left t ⟨h.1,ha⟩
  rcases le_total b t with hc|hc
  · exact right t ⟨hc,h.2⟩
  have d := n.defect m ht (δ := 1) zero_le_one (fun v hv => by
    linarith [((n.restrict hv).mass hv.1).1,((m.restrict hv).mass hv.1).2])
  apply sub_nonpos.mp
  apply d.middle ht hs.1 hb.2 (sub_nonpos.mpr (left _ (right_mem_Icc.mpr hs.1)))
    (sub_nonpos.mpr (right _ (left_mem_Icc.mpr hb.2))) _ t ⟨ha,hc⟩
  intro v hv hx
  have hv' := Ioo_subset_Icc_self hv
  have hu := Icc_subset_Icc hs.1 hb.2 hv'
  have hw := in_window ht hu
  have hy : bad ((r v - R v)/weight v) = 0 := max_eq_right (neg_nonpos.mpr hx.le)
  have hh := controlled_force ((m.restrict hu).mass hu.1) ((n.restrict hu).outside hw)
    ((m.restrict hu).outside hw) (weight_pos hw) (weight_bounds hw).2.1 (δ := 0)
    le_rfl (q := q v) (by simpa using h₂ v hv')
  simpa [hy] using hh

end Wind
