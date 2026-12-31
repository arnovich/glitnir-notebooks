import Strip.Marker
import Strip.Seeds
import Tilt.Match

/-! # Prescribing both terminal markers independently

On the left edge the combined marker loss is small. On the right
edge there must be a substantial loss. The two horizontal edges
put opposite signs on the difference of the markers. -/
namespace Chain.Strip
open Grid Set Tilt Filter
noncomputable section

def band (a : ℝ) : Prop := -22/1000000 ≤ a ∧ a ≤ -9/1000000

variable {d Q L R : ℝ} {a : Plane → Path}

private theorem continuous_high (q : ∀ x ∈ patch, ∃ d e, Shot d e (a x))
    (hc : ∀ t, ContinuousOn (fun x => a x t) patch) :
    ContinuousOn (fun x => high (a x)) patch := by
  have H : TendstoUniformlyOn (fun t x => V (a x t)) (fun x => high (a x)) atTop patch := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε he
    filter_upwards [eventually_gt_atTop (1+300/(ε/10))] with t ht x hx
    obtain ⟨d,e,h⟩ := q x hx
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h.le_high t))]
    have h₁ := h.small_energy (show 0 < ε/10 by positivity) ht
    have h₂ : 1 ≤ t := by linarith only [ht,show 0 < 300/(ε/10) by positivity]
    have h₃ : high (a x) ≤ V (a x t)+10*energy (a x t) :=
      le_of_tendsto h.high_limit ((eventually_ge_atTop t).mono fun _ ht => h.v_tail h₂ ht)
    linarith only [h₁,h₃]
  apply H.continuousOn
  apply Eventually.frequently
  apply Eventually.of_forall
  intro t
  exact ((continuous_apply 0).comp_continuousOn (hc t)).add
    ((continuous_apply 1).comp_continuousOn (hc t))

private theorem continuous_mark (q : ∀ x ∈ patch, ∃ d e, Shot d e (a x))
    (hc : ∀ t, ContinuousOn (fun x => a x t) patch) :
    ContinuousOn (fun x => mark (a x)) patch := by
  have c := continuous_low q hc
  have b := continuous_high q hc
  unfold mark finalD finalR
  fun_prop

private theorem signs {x : Plane} {w : Path}
    (hd : Small d) (hq : near Q) (hl : band L) (hr : band R) (hx : x ∈ patch)
    (q : Shot d (marker (init d Q x)) w) (hi : w 0 = init d Q x) :
    let r := mark w
    let l := mark (reverse w)
    (x.1 = 0 → L+R < l+r) ∧ (x.1 = 1/100 → l+r < L+R) ∧
    (x.2 = -(1/2000) → r-l < R-L) ∧ (x.2 = 1/2000 → R-L < r-l) := by
  have hi' : penalty (reverse w 0) = penalty (init d Q x) := by simp [reverse,hi,penalty,Tilt.mirror]
  have low₁ := q.mark_lower
  have low₂ := q.reflect.mark_lower
  have up₁ : mark w ≤ marker (init d Q x) := q.marker_final.2
  have up₂ : mark (reverse w) ≤ -marker (init d Q x) := q.reflect.marker_final.2
  rw [hi] at low₁
  rw [hi'] at low₂
  have hb := pen_le d Q hx
  obtain ⟨c,_,_⟩ := solve hd hq hx
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨_,_,u,v⟩ := coords hx
    have hp : penalty (init d Q x) ≤ 1/2000000 := by
      rw [pen,h]
      nlinarith only [u,v]
    linarith only [low₁,low₂,hp,hl.2,hr.2]
  · intro h
    have hm := magnitude hd hq hx
    have hj : 1/10000 ≤ penalty (init d Q x) := by
      rw [pen,h]
      linarith only [sq_nonneg x.2]
    have a := q.far_loss hm (by rw [hi]; exact hj)
    have b := q.reflect.far_loss (by rwa [abs_neg]) (by rw [hi']; exact hj)
    linarith only [a,b,hl.1,hr.1]
  · intro h
    have a : marker (init d Q x) ≤ -9/20000 := by
      rw [mark_init,h]
      linarith only [c]
    linarith only [low₂,up₁,a,hb,hr.1,hl.2]
  · intro h
    have a : 9/20000 ≤ marker (init d Q x) := by
      rw [mark_init,h]
      linarith only [c]
    linarith only [low₁,up₂,a,hb,hl.1,hr.2]

theorem prescribe (hd : Small d) (hq : near Q) (hl : band L) (hr : band R) :
    ∃ e w, Shot d e w ∧ shell d (w 0) = 4*Q ∧ mark (reverse w) = L ∧ mark w = R := by
  obtain ⟨φ,hφ,c⟩ := flows hd
  let a := fun x => φ (init d Q x)
  have hc : ∀ t, ContinuousOn (fun x => a x t) patch := fun t =>
    (c t).comp (init_cont d Q).continuousOn (fun _ hx => init_good hd hq hx)
  have q : ∀ x ∈ patch, Shot d (marker (init d Q x)) (a x) := fun _ hx =>
    ⟨(hφ _ (init_good hd hq hx)).2,hd⟩
  have init' : ∀ x ∈ patch, a x 0 = init d Q x := fun _ hx => (hφ _ (init_good hd hq hx)).1
  have h₁ := continuous_mark (a := a) (fun x hx => ⟨_,_,q x hx⟩) hc
  have h₂ : ContinuousOn (fun x => mark (reverse (a x))) patch := by
    apply continuous_mark (a := fun x => reverse (a x)) (fun x hx => ⟨_,_,(q x hx).reflect⟩)
    intro t
    have H : Continuous Tilt.mirror := by apply continuous_pi; intro i; fin_cases i <;> simp [Tilt.mirror] <;> fun_prop
    exact H.comp_continuousOn (hc (-t))
  have hs (x : Plane) (hx : x ∈ patch) := signs hd hq hl hr hx (q x hx) (init' x hx)
  let F := fun x => L+R-(mark (reverse (a x))+mark (a x))
  let G := fun x => mark (a x)-mark (reverse (a x))-(R-L)
  obtain ⟨x,hx,f,g⟩ := rectangle (a := 1/100) (b := 1/2000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (F := F) (G := G)
    (continuousOn_const.sub (h₂.add h₁)) ((h₁.sub h₂).sub continuousOn_const)
    (fun x hx h => sub_neg.mpr ((hs x hx).1 h))
    (fun x hx h => sub_pos.mpr ((hs x hx).2.1 h))
    (fun x hx h => sub_neg.mpr ((hs x hx).2.2.1 h))
    (fun x hx h => sub_pos.mpr ((hs x hx).2.2.2 h))
  unfold F at f
  unfold G at g
  exact ⟨_,_,q x hx,(congrArg (shell d) (init' x hx)).trans (init_shell hd hq hx),
    by linarith only [f,g],by linarith only [f,g]⟩

end
end Chain.Strip
