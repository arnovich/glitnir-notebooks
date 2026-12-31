import Coupling.Sensitivity
import Rigidity.High

/-! # Locating the couplings that meet the simple ceiling

Below the matching strength a slight relaxation of the middle
coupling already gives a strict upper bound. At the matching point
the integral inequalities alone are inconclusive. The cubic test
rules out equality there, including when a budget is supercritical. -/
namespace Chain
open Set Filter Topology
noncomputable section

def optimal_couplings (g P S : ℝ) : Set ℝ :=
  {K | 0 ≤ K ∧ IsLUB (joint g K P S) (P*S/((P+2*g)*(S+2*g)))}

variable {g K J P S : ℝ}

theorem optimal_iff (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (K : ℝ) :
    K ∈ optimal_couplings g P S ↔ 0 ≤ K ∧
      sSup (joint g K P S) = P*S/((P+2*g)*(S+2*g)) := by
  have H := isLUB_csSup (joint_nonempty K g hp.le hs.le) (joint_bdd hg hp hs K)
  exact ⟨fun h => ⟨h.1,H.unique h.2⟩,fun h => ⟨h.1,h.2 ▸ H⟩⟩

namespace Coupling

private theorem relaxed {z : ℝ} (hk : 0 ≤ K) (hp : 0 < P) (hs : 0 < S)
    (hj : K ≤ J) (hz : z ∈ joint g K P S) :
    ∃ x A B W, Record g J P S x z A B W := by
  obtain ⟨l,r,p,s,w,hlr,cp,cs,iw,hw,bp,bs,rfl⟩ := hz
  have loss := hw.loss hlr
  have flow := hw.flow hlr
  rcases iw with ⟨x,a,b,y⟩
  simp only [population,right,x,a,b,y] at loss flow
  refine ⟨w.x r,fluence w.a l r,fluence w.b l r,|cross w.a w.b l r|,?_,?_,?_,?_,?_⟩
  · linarith only [loss,sq_nonneg (w.a r),sq_nonneg (w.b r)]
  · have u := mul_le_mul_of_nonneg_left (le_abs_self (cross w.a w.b l r)) hk
    have v := mul_le_mul_of_nonneg_right hj (abs_nonneg (cross w.a w.b l r))
    linear_combination flow + sq_nonneg (w.b r) + 2*u + 2*v
  · simpa only [hw.source hlr cp,x] using capped_cross hlr cp hw.a_cont hp bp
  · simpa only [hw.signal hlr cs,y,sub_zero] using capped_cross hlr cs hw.b_cont hs bs
  rcases le_total 0 (cross w.a w.b l r) with h | h
  · rw [abs_of_nonneg h]
    exact square_integral hlr hw.a_cont hw.b_cont _ _
  · rw [abs_of_nonpos h]
    linear_combination square_integral hlr hw.a_cont hw.b_cont (-(2*J)) (S+2*g)

private theorem before (hg : 0 < g) (hp : 0 < P) (hs : 0 < S)
    (h : K ∈ optimal_couplings g P S) : (P+2*g)*(S+2*g) ≤ 4*K^2 := by
  by_contra! hbad
  let U := (P+2*g)*(S+2*g)
  let A := (P-2*g)*(S+2*g)
  let B := (S-2*g)*(P+2*g)
  have a : A < U := mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have b : B < U := by
    unfold B U
    rw [mul_comm (P+2*g)]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  obtain ⟨V,hV,hu⟩ := exists_between (max_lt hbad (max_lt a b))
  have hv : 0 < V := (show 0 ≤ 4*K^2 by positivity).trans_lt ((le_max_left _ _).trans_lt hV)
  let J := Real.sqrt (V/4)
  have hj : 0 < J := Real.sqrt_pos.mpr (by positivity)
  have eq : 4*J^2 = V := by unfold J; rw [Real.sq_sqrt (by positivity)]; ring
  have hk : K ≤ J := by nlinarith only [eq,hj,(le_max_left _ _).trans_lt hV]
  have hb : (P-2*g)*(S+2*g) ≤ 4*J^2 := by
    rw [eq]
    exact (le_max_left A B).trans ((le_max_right _ _).trans hV.le)
  have hc : (S-2*g)*(P+2*g) ≤ 4*J^2 := by
    rw [eq]
    exact (le_max_right A B).trans ((le_max_right _ _).trans hV.le)
  have e : 4*J^2 < U := eq.trans_lt hu
  have H : P*S/U ≤ 16*J^2*P*S/(U+4*J^2)^2 := by
    apply h.2.2
    intro z hz
    obtain ⟨_,_,_,_,m⟩ := relaxed h.1 hp hs hk hz
    exact m.matched hg hj hp hs hb hc e.le
  have pos : 0 < U := by unfold U; positivity
  rw [div_le_div_iff₀ pos (by positivity)] at H
  linarith only [H,mul_pos (mul_pos hp hs) (sq_pos_of_pos (sub_pos.mpr e))]

private theorem at_line (hg : 0 < g) (hp : 0 < P) (hs : 0 < S)
    (h : K ∈ optimal_couplings g P S) (line : (P+2*g)*(S+2*g) = 4*K^2)
    (lt : S < P) : False := by
  have hk : 0 < K := lt_of_le_of_ne h.1 (by
    rintro rfl
    linarith only [line,show 0 < (P+2*g)*(S+2*g) by positivity])
  have cp : (P-2*g)*(S+2*g) < 4*K^2 := by
    rw [← line]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have cq : (S-2*g)*(P+2*g) < 4*K^2 := by
    rw [← line,mul_comm (P+2*g)]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have cs : S^2 < 4*(g^2+K^2) := by
    nlinarith only [line,mul_pos hs (sub_pos.mpr lt),mul_pos hg hp,mul_pos hg hs,sq_nonneg g]
  obtain ⟨q⟩ := Rigidity.parameters hg hk hp hs cp cq cs line.ge
  obtain ⟨u,hu,up⟩ := q.gap hg hp hs lt.ne'
  have eq : envelope g K P S = P*S/((P+2*g)*(S+2*g)) := by
    rw [envelope,ite_eq_left line.ge,line]
    field_simp
    ring
  rw [eq] at hu
  exact hu.not_ge (h.2.2 fun _ hz => up _ hz)

end Coupling

/-- Unequal caps can meet the simple ceiling only strictly past the
matching strength. This statement has no subcriticality hypothesis. -/
theorem optimal_above (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (hne : P ≠ S)
    (h : K ∈ optimal_couplings g P S) : (P+2*g)*(S+2*g) < 4*K^2 := by
  refine lt_of_le_of_ne (Coupling.before hg hp hs h) ?_
  intro eq
  rcases lt_or_gt_of_ne hne with e | e
  · have hh : K ∈ optimal_couplings g S P := by
      simp only [optimal_couplings,mem_ofPred_eq]
      rw [joint_swap,mul_comm S P,mul_comm (S+2*g)]
      exact h
    exact Coupling.at_line hg hs hp hh ((mul_comm _ _).trans eq) e
  · exact Coupling.at_line hg hp hs h eq e

theorem optimal_compact (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (hne : P ≠ S) :
    IsCompact (optimal_couplings g P S) := by
  have e : optimal_couplings g P S = Ici 0 ∩
      {K | sSup (joint g K P S) = P*S/((P+2*g)*(S+2*g))} :=
    Set.ext (fun K => optimal_iff hg hp hs K)
  have closed : IsClosed (optimal_couplings g P S) := by
    rw [e]
    exact isClosed_Ici.inter (isClosed_eq (coupling_continuous hg hp hs) continuous_const)
  obtain ⟨b,hb⟩ := eventually_atTop.1
    ((fast_limit hg hp hs).eventually (gt_mem_nhds (fast_strict hg hp hs hne)))
  apply isCompact_Icc.of_isClosed_subset (s := Icc 0 b) closed
  intro K hK
  obtain ⟨k,x⟩ := (optimal_iff hg hp hs K).mp hK
  exact ⟨k,le_of_not_gt fun h => (hb K h.le).ne x⟩

end
end Chain
