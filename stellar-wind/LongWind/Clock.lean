import LongWind.Field
import LongWind.Projection

/-! The auxiliary field has a global bound. Apply the Picard theorem on
a ball that grows with the requested duration, then remove the change
of speed using the projection estimate. -/

noncomputable section
namespace LongWind
open OrbitLoss OrbitLoss.Auxiliary Set Real

variable {T : ℝ} {q θ y p : ℝ → ℝ}

theorem auxiliary (ht : 0 ≤ T) (d : Law T q) :
    ∃ θ y p, Motion T (fun t => rate (y t) (p t)) q y p ∧
      Sweep T θ (fun t => rate (y t) (p t)) := by
  let start : Icc 0 T := ⟨0,left_mem_Icc.mpr ht⟩
  let R := 2*T
  have hr : 0 ≤ R := by unfold R; positivity
  have pic : IsPicardLindelof (field q) start 0 ⟨R,hr⟩ 0 2
      ⟨1+3*(R+1),by positivity⟩ := {
    lipschitzOnWith := fun t h => field_lip hr (d.bounds h)
    continuousOn := by
      intro z _
      exact continuousOn_const.prodMk
        ((continuousOn_const.add d.cont).const_mul (rate z.1 z.2))
    norm_le := by
      intro t h z _
      simpa using field_bound (d.bounds h) z
    mul_max_le := by
      norm_num [R,start,max_eq_left ht]
      exact le_rfl
  }
  obtain ⟨Z,h₀,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change Z 0 = 0 at h₀
  have cz : ContinuousOn Z (Icc 0 T) := fun t h => (hd t h).continuousWithinAt
  have de (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt Z (field q t (Z t)) t :=
    (hd t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  let v := fun t => rate (Z t).1 (Z t).2
  let θ := fun s => ∫ t in (0:ℝ)..s, held ht v t
  have cv : ContinuousOn v (Icc 0 T) := rate_cont.comp_continuousOn cz
  have cs := held_cont ht cv
  have hθ : Sweep T θ v := by
    refine ⟨by simp [θ],fun t _ => (primitive cs t).continuousAt.continuousWithinAt,?_,
      fun _ _ => (rate_range _ _).1⟩
    intro t h
    simpa only [θ,held_eq ht v (Ioo_subset_Icc_self h)] using primitive cs t
  refine ⟨θ,fun t => (Z t).1,fun t => (Z t).2,
    ⟨cz.fst,cz.snd,by simp [h₀],by simp [h₀],?_,?_⟩,hθ⟩
  · intro t h
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (de t h)
  intro t h
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (de t h)

lemma physical_rate {x u : ℝ} (hl : -1 ≤ x) (hu : x ≤ 0) (hp : |u| ≤ 1) :
    rate x u = (1+x)^2 := by
  simp [rate,speed,brake,abs_of_nonpos hu,max_eq_left (show 0 ≤ 1+x by linarith),
    max_eq_right (sub_nonpos.mpr hp)]

/-- Before we know the radius is finite, the upper projection bound
gives y≤0. Then the auxiliary derivative of 1+y factors through 1+y.
An integrating factor excludes a first zero at finite time. -/
lemma positive (m : Motion T (fun t => rate (y t) (p t)) q y p)
    (h : Sweep T θ (fun t => rate (y t) (p t))) (d : Law T q)
    (ht : 0 ≤ T) {t : ℝ} (hs : t ∈ Icc 0 T) : 0 < 1+y t := by
  let a := fun s => max (1+y s) 0 * p s
  have cw : Continuous (fun x : ℝ => max (1+x) 0) := by fun_prop
  have ca : ContinuousOn a (Icc 0 T) := (cw.comp_continuousOn m.cy).mul m.cp
  let A := fun u => ∫ s in (0:ℝ)..u, held ht a s
  have hh (s : ℝ) : HasDerivAt A (held ht a s) s := primitive (held_cont ht ca) s
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun s => (hh s).continuousAt
  let G := fun s => (1+y s)*exp (A s)
  have cg : ContinuousOn G (Icc 0 T) := (continuousOn_const.add m.cy).mul cA.rexp.continuousOn
  have dg (s : ℝ) (hu : s ∈ Ioo 0 T) : HasDerivAt G 0 s := by
    have hv := Ioo_subset_Icc_self hu
    obtain ⟨_,hy,hp⟩ := strip (m.restrict hv.2) (h.restrict hv.2) (d.restrict hv) hv.1
    have hb : brake (p s) = 1 := by
      simp [brake,max_eq_right (sub_nonpos.mpr (hp.trans (d.bounds hv).2))]
    convert ((m.dy s hu).const_add 1).mul (hh s).exp using 1
    rw [held_eq ht a hv]
    simp only [rate,hb,mul_one,speed,abs_of_nonpos hy,sub_neg_eq_add,a]
    rcases le_total 0 (1+y s) with h₁|h₁
    · rw [max_eq_left h₁]
      ring
    rw [max_eq_right h₁]
    ring
  have hg := rising (g := fun _ => 0) cg dg (fun _ _ => le_rfl)
    (left_mem_Icc.mpr ht) hs hs.1
  simp [G,A,m.y0] at hg
  exact pos_of_mul_pos_left (zero_lt_one.trans_le hg) (exp_pos _).le

theorem exists_motion (ht : 0 ≤ T) (d : Law T q) : ∃ θ r p, Newton T θ q r p := by
  obtain ⟨θ,y,p,m,h⟩ := auxiliary ht d
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) : rate (y s) (p s) = (1 + y s)^2 := by
    have hv := Ioo_subset_Icc_self hs
    obtain ⟨_,hy,hp⟩ := strip (m.restrict hv.2) (h.restrict hv.2) (d.restrict hv) hv.1
    exact physical_rate (by linarith [positive m h d ht hv]) hy (hp.trans (d.bounds hv).2)
  have h' : Sweep T θ (fun s => (1 + y s)^2) :=
    ⟨h.start,h.cont,fun s hs => by rw [← he s hs]; exact h.speed s hs,fun _ _ => sq_nonneg _⟩
  have m' : Motion T (fun s => (1 + y s)^2) q y p :=
    ⟨m.cy,m.cp,m.y0,m.p0,fun s hs => by rw [← he s hs]; exact m.dy s hs,
      fun s hs => by rw [← he s hs]; exact m.dp s hs⟩
  exact ⟨θ,_,p,m'.newton h' (fun s hs => positive m h d ht hs)⟩

end LongWind
