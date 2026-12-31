import Tilt.Bracket
import Tilt.Family

/-! # Matching the forward and backward limits

The same seed parameter controls the two ends of the experiment.
A sign change selects one seed with U(+∞)=V(−∞). Their common
value gives the damping. Conservation then determines the exact
relation between the two positive budgets. -/
namespace Chain.Tilt
open Set Filter Topology
noncomputable section

variable {g K P S d e : ℝ} {w : Path}

theorem matched (hd : Small d) :
    ∃ e w, Shot d e w ∧ low w = low (reverse w) := by
  obtain ⟨a,ha,hc⟩ := family hd
  have q : ∀ e ∈ seeds, Shot d e (a e) := fun e he => ⟨ha e he,hd⟩
  have left := continuous_low (fun e he => ⟨d,e,q e he⟩) hc
  have right : ContinuousOn (fun e => low (reverse (a e))) seeds := by
    refine continuous_low (a := fun e => reverse (a e))
      (fun e he => ⟨-d,-e,(q e he).reflect⟩) ?_
    intro t
    have H : Continuous mirror := by apply continuous_pi; intro i; fin_cases i <;> simp [mirror] <;> fun_prop
    exact H.comp_continuousOn (hc (-t))
  have b : (-1:ℝ)/100 ≤ 1/100 := by norm_num
  have l := q _ (left_mem_Icc.mpr b)
  have r := q _ (right_mem_Icc.mpr b)
  have hl := (l.left_of rfl).trans (l.reflect.right_of (by norm_num))
  have hr := (r.reflect.left_of (by norm_num)).trans (r.right_of rfl)
  obtain ⟨e,he,h⟩ := intermediate_value_Icc b (left.sub right)
    (show 0 ∈ Icc _ _ from ⟨sub_nonpos.mpr hl.le,sub_nonneg.mpr hr.le⟩)
  exact ⟨e,a e,q e he,sub_eq_zero.mp h⟩

theorem Shot.conserved (q : Shot d e w) :
    (2+d)*(low w)^2+(2-d)*(high w)^2 = shell d (w 0) := by
  have H : Tendsto (fun t => shell d (w t)) atTop
      (𝓝 ((2+d)*(low w)^2+(2-d)*(high w)^2)) := by
    simpa [shell] using
      (((q.low_limit.pow 2).add (q.p_limit.pow 2)).const_mul (2+d)).add
        (((q.high_limit.pow 2).add (q.s_limit.pow 2)).const_mul (2-d))
  have h : Tendsto (fun t => shell d (w t)) atTop (𝓝 (shell d (w 0))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    refine shell_fixed (w := w) (u := fun _ => 1)
      ?_ (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    intro x _
    rw [one_smul]
    exact (q.ode x).hasDerivWithinAt
  exact tendsto_nhds_unique H h

structure Fit (g K P S d e : ℝ) (w : Path) : Prop extends Shot d e w where
  dpos : 0 < d
  kpos : 0 < K
  link : K^2 = 4-d^2
  left : low (reverse w) = g
  right : low w = g
  pump : high (reverse w) = g+P
  readout : high w = g+S

theorem fit (hd : 0 < d) (hs : Small d) : ∃ g K P S e w, Fit g K P S d e w := by
  obtain ⟨e,w,q,h⟩ := matched hs
  have hK : 0 < 4-d^2 := by nlinarith only [hd,(abs_le.mp hs).2]
  exact ⟨low w,Real.sqrt (4-d^2),high (reverse w)-low w,high w-low w,e,w,
    ⟨q,hd,Real.sqrt_pos.mpr hK,Real.sq_sqrt hK.le,h.symm,rfl,by ring,by ring⟩⟩

namespace Fit
variable (h : Fit g K P S d e w)
include h

theorem hg : 0 < g := h.low_pos.trans_eq h.right

theorem budgets : 9/5 ≤ P ∧ P ≤ 11/5 ∧ 9/5 ≤ S ∧ S ≤ 11/5 := by
  have hp := h.reflect.d_bounds
  have hs := h.d_bounds
  unfold finalD at hp hs
  rw [h.left,h.pump] at hp
  rw [h.right,h.readout] at hs
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hp.1,hp.2,hs.1,hs.2]

theorem hp : 0 < P := by linarith only [h.budgets.1]
theorem hs : 0 < S := by linarith only [h.budgets.2.2.1]

theorem below : P^2 < 4*(g^2+K^2) ∧ S^2 < 4*(g^2+K^2) := by
  have b : 3 ≤ K^2 := by nlinarith only [h.link,h.dpos,(abs_le.mp h.small).2]
  constructor <;> nlinarith only [h.hp,h.hs,h.budgets.2.1,h.budgets.2.2.2,b,sq_nonneg g]

theorem relation : (2-d)*S*(S+2*g) = (2+d)*P*(P+2*g) := by
  have a := h.conserved
  have b := h.reflect.conserved
  rw [h.right,h.readout] at a
  rw [h.left,h.pump] at b
  have eq : shell (-d) (reverse w 0) = shell d (w 0) := by
    simp [shell,reverse,mirror,U,V,p,s]
    ring
  rw [eq] at b
  linear_combination a-b

theorem unequal : P < S := by
  have H : P*(P+2*g) < S*(S+2*g) := by
    have hp := h.hp
    have hs := h.hs
    have hg := h.hg
    have hd := h.dpos
    have u : 0 < d*(P*(P+2*g)+S*(S+2*g)) := by positivity
    linarith only [h.relation,u]
  by_contra! hle
  exact H.not_ge (mul_le_mul hle (by linarith only [hle]) (by linarith only [h.hs,h.hg]) h.hp.le)

end Fit
end
end Chain.Tilt
