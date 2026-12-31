import Tilt.Experiment

/-! # Exact sharpness for an asymmetric family

A fixed matched orbit supplies both controls. Truncate it at ±T.
Its initial discrepancy from the pure source vanishes as T increases,
and dissipation prevents that discrepancy from growing. -/
namespace Chain.Tilt
open Set Filter Topology
noncomputable section

variable {g K P S d e M N : ℝ} {w : Path}

namespace Fit
variable (h : Fit g K P S d e w)
include h

theorem initial_limit (hm : 0 < M) (H : M = P+2*g) (N : ℝ) :
    Tendsto (fun t => defect (reference g M N w) (-t)) atTop (𝓝 0) := by
  have a : Tendsto (fun t => U (w (-t))) atTop (𝓝 (g+P)) := by
    have q := h.reflect.high_limit
    rw [h.pump] at q
    simpa [U,V,reverse,mirror,sub_eq_add_neg] using q
  have b : Tendsto (fun t => V (w (-t))) atTop (𝓝 g) := by
    have q := h.reflect.low_limit
    rw [h.left] at q
    simpa [U,V,reverse,mirror] using q
  have c : Tendsto (fun t => p (w (-t))) atTop (𝓝 0) := by
    simpa [s,p,reverse,mirror,sub_eq_add_neg] using h.reflect.s_limit
  have f : Tendsto (fun t => s (w (-t))) atTop (𝓝 0) := by
    simpa [s,p,reverse,mirror] using h.reflect.p_limit
  have hx : Tendsto (fun t => 1-(U (w (-t))+g)/M) atTop (𝓝 0) := by
    have q := ((a.add_const g).div_const M).const_sub 1
    rw [show g+P+g = M by linarith only [H],div_self hm.ne',sub_self] at q
    exact q
  simpa [defect,reference] using ((((hx.pow 2).add ((c.div_const M).pow 2)).add
    ((f.div_const N).pow 2)).add (((b.sub_const g).div_const N).pow 2))

theorem final_limit (M N : ℝ) :
    Tendsto (fun t => (S/N-(reference g M N w).y t)^2) atTop (𝓝 0) := by
  have H := h.high_limit
  rw [h.readout] at H
  simpa [reference] using ((((H.sub_const g).div_const N).const_sub (S/N)).pow 2)

theorem exact_value : IsLUB (joint g K P S) (P*S/((P+2*g)*(S+2*g))) := by
  obtain ⟨M,N,hm,hn,H,a,b,eq⟩ := h.conversion
  have hg := h.hg
  have hp := h.hp
  have hs := h.hs
  constructor
  · intro z hz
    obtain ⟨_,_,_,_,record⟩ := observations hp hs hz
    exact record.simple hg hp hs
  intro c hc
  apply le_of_forall_pos_le_add
  intro ε he
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  have hη' := sq_pos_of_pos hη
  obtain ⟨T,ht,hl,hr⟩ := ((eventually_gt_atTop 0).and
    (((h.initial_limit hm H N).eventually (gt_mem_nhds hη')).and
     ((h.final_limit M N).eventually (gt_mem_nhds hη')))).exists
  have ht' := neg_le_self ht.le
  have hm' := h.reference_motion hm hn a b (-T) T
  have hA : S/N ≤ 1 := by
    have h₀ : (S/N)^2 ≤ 1 := by
      rw [eq,div_le_one (by positivity)]
      nlinarith only [mul_pos hs hg,mul_pos hp hg,sq_nonneg g]
    nlinarith only [h₀]
  obtain ⟨pac,sac⟩ := h.drives
  obtain ⟨z,iz,hz⟩ := exists_motion ht' g K pac sac
  have out := reset_bound ht' hg hη (by positivity : 0 ≤ S/N) hA hm' hl.le hr.le iz hz
  obtain ⟨bp,bs⟩ := h.caps ht'
  have hb : (z.y T)^2 ≤ c :=
    hc (show (z.y T)^2 ∈ joint g K P S from
      ⟨-T,T,pumpDrive w,stokesDrive w,z,ht',pac,sac,iz,hz,bp,bs,rfl⟩)
  unfold η at out
  linarith only [out,eq,hb]

theorem side : (P+2*g)*(S+2*g) ≤ 4*K^2 := by
  have hp := h.hp
  have hs := h.hs
  have hk := h.kpos
  have hg := h.hg
  obtain ⟨cp,cs⟩ := h.below
  have bp := (strict_region hg hk hs cp cs).le
  have bs := (strict_region hg hk hp cs cp).le
  have H : P*S/((P+2*g)*(S+2*g)) ≤ envelope g K P S :=
    h.exact_value.2 fun _ hz => two_caps hg hk hp hs bp bs hz
  by_contra! hbad
  rw [envelope,ite_eq_left hbad.le,div_le_div_iff₀ (by positivity) (by positivity)] at H
  have pos := mul_pos (mul_pos hp hs) (sq_pos_of_pos (sub_pos.mpr hbad))
  linarith only [H,pos]

end Fit
end
end Chain.Tilt

namespace Chain

/-- For every specified positive tilt d up to 10⁻⁵ there are strictly
unequal positive budgets on the simple branch for which the simple
bound is sharp. The measured relation fixes their relative asymmetry.
The experiment durations are finite, with no common upper bound. -/
theorem asymmetric_sharp {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/100000) :
    ∃ (g K P S : ℝ), 0 < g ∧ 0 < K ∧ 0 < P ∧ P < S ∧
      P^2 < 4*(g^2+K^2) ∧ S^2 < 4*(g^2+K^2) ∧ K^2 = 4-d^2 ∧
      (2-d)*S*(S+2*g) = (2+d)*P*(P+2*g) ∧ (P+2*g)*(S+2*g) ≤ 4*K^2 ∧
      IsLUB (joint g K P S) (P*S/((P+2*g)*(S+2*g))) := by
  obtain ⟨g,K,P,S,e,w,h⟩ := Tilt.fit hd (by unfold Tilt.Small; rwa [abs_of_pos hd])
  exact ⟨g,K,P,S,h.hg,h.kpos,h.hp,h.unequal,h.below.1,h.below.2,h.link,h.relation,
    h.side,h.exact_value⟩

end Chain
