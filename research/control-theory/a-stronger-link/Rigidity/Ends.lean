import Rigidity.Integral

/-! # The obstruction is uniform

Reachable endpoints need not form a closed set. We place them inside
a compact set cut out by the integrated moment inequality, and show that
this entire set misses the proposed sharp output. -/
namespace Chain.Rigidity
open Set Metric
noncomputable section

variable {g K P S z : ℝ}

theorem oriented (hz : z ∈ joint g K P S) :
    ∃ (l r : ℝ) (p s : ℝ → ℝ) (w : Amplitudes), l ≤ r ∧ Continuous p ∧ Continuous s ∧
      Prepared w l ∧ Motion g K p s l r w ∧ fluence p l r ≤ P ∧ fluence s l r ≤ S ∧
      0 ≤ w.y r ∧ (w.y r)^2 = z := by
  obtain ⟨l,r,p,s,w,hlr,hp,hs,iz,hw,bp,bs,rfl⟩ := hz
  rcases le_total 0 (w.y r) with h | h
  · exact ⟨l,r,p,s,w,hlr,hp,hs,iz,hw,bp,bs,h,rfl⟩
  let v : Amplitudes := ⟨w.x,w.a,w.b,-w.y⟩
  have iv : Prepared v l := ⟨iz.1,iz.2.1,iz.2.2.1,by simp [v,iz.2.2.2]⟩
  have hv : Motion g K p (-s) l r v := by
    refine ⟨hw.input,hw.first,?_,?_⟩
    · intro t ht
      exact (hw.second t ht).congr_deriv (by simp [v])
    · intro t ht
      exact (hw.output t ht).neg.congr_deriv (by simp [v])
  exact ⟨l,r,p,-s,v,hlr,hp,hs.neg,iv,hv,bp,by simpa [fluence] using bs,
    neg_nonneg.mpr h,neg_sq _⟩

theorem compact_gap (hg : 0 < g) (f : Vector → ℝ) (hf : Continuous f)
    (test : ∀ {l r : ℝ} {p s : ℝ → ℝ} {v : Amplitudes}, l ≤ r →
      Continuous p → Continuous s → Motion g K p s l r v → Prepared v l →
      fluence p l r ≤ P → fluence s l r ≤ S → 0 ≤ v.y r →
        f ![v.x r,v.a r,v.b r,v.y r] ≤ 0)
    (strict : ∀ v : Vector, 0 ≤ v 3 → f v ≤ 0 → (v 3)^2 < envelope g K P S) :
    ∃ U < envelope g K P S, ∀ z ∈ joint g K P S, z ≤ U := by
  let D := (closedBall (0 : Vector) 1 ∩ {v | 0 ≤ v 3}) ∩ {v | f v ≤ 0}
  have hc : IsCompact D :=
    ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_apply _))).inter_right
      (isClosed_le hf continuous_const)
  have pick : ∀ z ∈ joint g K P S, ∃ v ∈ D, (v 3)^2 = z := by
    intro z hz
    obtain ⟨l,r,p,s,v,hlr,hp,hs,iv,hv,bp,bs,hy,hz⟩ := oriented hz
    exact ⟨![v.x r,v.a r,v.b r,v.y r],
      ⟨⟨in_ball (state_bound hg hv iv (right_mem_Icc.mpr hlr)),hy⟩,
      test hlr hp hs hv iv bp bs hy⟩,hz⟩
  rcases D.eq_empty_or_nonempty with hD | hD
  · refine ⟨envelope g K P S-1,by linarith,?_⟩
    intro z hz
    obtain ⟨v,hv,_⟩ := pick z hz
    rw [hD] at hv
    exact False.elim hv
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn hD ((continuous_apply 3).pow 2).continuousOn
  refine ⟨(w 3)^2,strict w hw.1.2 hw.2,?_⟩
  intro z hz
  obtain ⟨v,hv,rfl⟩ := pick z hz
  exact hmax hv

namespace Parameters

variable (q : Parameters g K P S)

theorem forced {x a b y : ℝ} (hy : q.A ≤ y) (hr : q.root x a b y ≤ q.cap) :
    x = q.leftover ∧ a = 0 ∧ b = 0 ∧ y = q.A := by
  have hu := q.upos
  have hby := mul_nonneg hu.le (sq_nonneg b)
  have hy2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.apos.le hy 2) hu.le
  have hd := div_pos (mul_pos (by norm_num : (0:ℝ) < 2) q.dpos) q.npos
  unfold root cap at hr
  have he : y = q.A := by
    refine le_antisymm ?_ hy
    apply le_of_mul_le_mul_left _ hd
    linarith only [hr,hy2,sq_nonneg (x-q.leftover),sq_nonneg a,hby]
  rw [he] at hr
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ?_),sq_eq_zero_iff.mp ?_,
    sq_eq_zero_iff.mp ?_,he⟩
  · linarith only [hr,sq_nonneg (x-q.leftover),sq_nonneg a,hby]
  · linarith only [hr,sq_nonneg (x-q.leftover),sq_nonneg a,hby]
  · apply le_antisymm _ (sq_nonneg b)
    apply le_of_mul_le_mul_left _ hu
    linarith only [hr,sq_nonneg (x-q.leftover),sq_nonneg a]

private theorem different (hne : P ≠ S) : q.moment q.leftover 0 0 q.A ≠ q.moment 1 0 0 0 := by
  have e : q.moment q.leftover 0 0 q.A-q.moment 1 0 0 0 = q.m*(S-P)^3/4 := by
    simp only [moment,q.ends.1,q.ends.2]
    ring
  exact sub_ne_zero.mp (e.trans_ne (div_ne_zero (mul_ne_zero q.mpos.ne'
    (pow_ne_zero _ (sub_ne_zero.mpr hne.symm))) (by norm_num)))

include q in
theorem gap (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (hne : P ≠ S) :
    ∃ U < envelope g K P S, ∀ z ∈ joint g K P S, z ≤ U := by
  obtain ⟨B,_,hi⟩ := q.integrated hg hp hs
  let f := fun v : Vector => max (q.root (v 0) (v 1) (v 2) (v 3)-q.cap)
    ((q.moment (v 0) (v 1) (v 2) (v 3)-q.moment 1 0 0 0)^2 -
    B*(q.cap-q.root (v 0) (v 1) (v 2) (v 3)+q.boundary (v 0) (v 3)))
  have hf : Continuous f := by simp only [f,moment,level,root,boundary]; fun_prop
  apply compact_gap hg f hf
  · intro l r p s w hlr h1 h2 hz iz bp bs _
    exact max_le (sub_nonpos.mpr (q.measured hs hlr h1 h2 hz iz bp bs).1)
      (sub_nonpos.mpr (hi hlr h1 h2 hz iz bp bs))
  intro v hy h
  by_contra! hbad
  rw [← q.target] at hbad
  have he := sq_le_sq.mp hbad
  rw [abs_of_pos q.apos,abs_of_nonneg hy] at he
  unfold f at h
  obtain ⟨hr,hh⟩ := max_le_iff.mp h
  have hδ := sub_nonpos.mp hh
  obtain ⟨hx,ha,hb,hz⟩ := q.forced he (sub_nonpos.mp hr)
  rw [hx,ha,hb,hz] at hδ
  have hcap : q.root q.leftover 0 0 q.A = q.cap := by simp [root,cap]
  have hbd : q.boundary q.leftover q.A = 0 := sub_eq_zero.mpr q.edge.symm
  rw [hcap,sub_self,hbd,add_zero,mul_zero] at hδ
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr (q.different hne))).not_ge hδ

end Parameters
end
end Chain.Rigidity
