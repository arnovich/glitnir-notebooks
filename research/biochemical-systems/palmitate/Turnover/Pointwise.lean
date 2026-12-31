module

public import Turnover.Transient

/-! A pointwise estimate requires more initial information than the
cumulative estimate. These bounds use only aggregate concentrations. -/
@[expose] public section
noncomputable section
namespace Turnover
open Set

/-- An illustrative range at the beginning of a window. -/
structure Initial (x : State) : Prop where
  W : x.W ∈ Icc 2400 2430
  P : x.P ∈ Icc 8 27
  L : x.L ≤ 1

namespace State
variable {x : State}

theorem B_upper (hx : x.Physical) {w : ℝ} (hw : 0 ≤ w) (h : w ≤ x.W) :
    x.B ≤ kB * ki / (ki + w) * eB := by
  have hp := add_pos_of_pos_of_nonneg (by norm_num [ki] : 0 < ki) hw
  exact mul_le_mul
    (div_le_div_of_nonneg_left (by norm_num [kB, ki]) hp (by linarith only [h]))
    hx.b_le hx.b (div_nonneg (by norm_num [kB, ki]) hp.le)

theorem J_upper (hx : x.Physical) : x.J ≤ 0.2 * x.P := by
  unfold J P
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hn := hx.p i
  rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hn])]
  unfold vmax
  linarith only [hn, sq_nonneg (x.p i)]

end State

variable {a b : ℝ} {z : ℝ → State}

theorem stock_lower (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (hi : Initial (z a)) (t : ℝ) (ht : t ∈ Icc a b) : 2381 ≤ (z t).W := by
  have h0 := hz.physical a (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hs : Start (z a) 2441 (2408 - (z a).W) :=
    Start.of_pools h0 (by linarith only) (by linarith only [hi.W.1, hi.P.1])
      (by linarith only [hi.W.1])
  have hw := stock_floor hz hd central hs (by norm_num) (by norm_num [growth]) t ht
  linarith only [hw]

theorem B_ceiling (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (hi : Initial (z a)) (t : ℝ) (ht : t ∈ Icc a b) : (z t).B ≤ 1.504 :=
  (State.B_upper (hz.physical t ht) (by norm_num) (stock_lower hz hd hi t ht)).trans
    (by norm_num [kB, ki, eB])

/-- PlsC removes LPA fast enough above the indicated threshold. -/
theorem L_ceiling (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (hi : Initial (z a)) (t : ℝ) (ht : t ∈ Icc a b) : (z t).L ≤ 1.01 := by
  have h0 := hz.physical a (left_mem_Icc.mpr (ht.1.trans ht.2))
  have d (s) (hs : s ∈ Icc a b) := ((hz.dc s hs).const_mul v).sub (hz.dL s hs)
  have hc : ContinuousOn (fun s => v * (z s).c - (z s).L) (Icc a b) :=
    fun s hs => (d s hs).continuousWithinAt
  have h : -1 ≤ v * (z t).c - (z t).L := by
    refine one_bound hc (by unfold v; linarith only [hi.L, h0.c]) ?_ t ht
    intro s hs hlt
    have hx := hz.physical s hs
    have hl : 0.2 ≤ (z s).L := by unfold v at hlt; linarith only [hx.c, hlt]
    have hr := State.second_rate hx (hd s hs) hl
    exact ⟨_, d s hs, by linarith only [hr, B_ceiling hz hd hi s hs]⟩
  have he := (hz.physical t ht).c_le
  unfold eC at he
  unfold v at h
  linarith only [he, h]

theorem precursor_ceiling (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (hi : Initial (z a)) (t : ℝ) (ht : t ∈ Icc a b) : (z t).L + (z t).P ≤ 33 := by
  have d (s) (hs : s ∈ Icc a b) := ((hz.dL s hs).add (hz.dP s hs)).neg
  have hc : ContinuousOn (fun s => -((z s).L + (z s).P)) (Icc a b) :=
    fun s hs => (d s hs).continuousWithinAt
  apply neg_le_neg_iff.mp
  refine one_bound hc (by linarith only [hi.L, hi.P.2]) ?_ t ht
  intro s hs hlt
  have hp : 31.9 ≤ (z s).P := by linarith only [hlt, L_ceiling hz hd hi s hs]
  have hj : 1.504 < (z s).J := State.plenty_PA (hz.physical s hs) hp
    (by norm_num [vmax]) (by norm_num [vmax])
  exact ⟨_, d s hs, by linarith only [hj, B_ceiling hz hd hi s hs]⟩

theorem stock_upper (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (hi : Initial (z a)) (t : ℝ) (ht : t ∈ Icc a b) : (z t).W ≤ 2493 := by
  have d (s) (hs : s ∈ Icc a b) := (((hz.dL s hs).add (hz.dP s hs)).add (hz.dW s hs)).neg
  have hc : ContinuousOn (fun s => -((z s).L + (z s).P + (z s).W)) (Icc a b) :=
    fun s hs => (d s hs).continuousWithinAt
  have h : -2493 ≤ -((z t).L + (z t).P + (z t).W) := by
    refine one_bound hc (by linarith only [hi.L, hi.P.2, hi.W.2]) ?_ t ht
    intro s hs hlt
    have hw : 2460 ≤ (z s).W := by linarith only [hlt, precursor_ceiling hz hd hi s hs]
    have hb := State.B_upper (hz.physical s hs) (by norm_num) hw
    have hp : (z s).B < (z s).removal := by
      unfold State.removal growth
      unfold kB ki eB at hb
      linarith only [hb, hw]
    exact ⟨_, d s hs, by linarith only [hp]⟩
  have hx := hz.physical t ht
  linarith only [h, State.L_nonneg _ hx, State.P_nonneg _ hx]

/-- At small PA, synthesis is bounded above. Comparing the two incoming
stages then prevents the PA pool from reaching zero. -/
theorem PA_floor (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (hi : Initial (z a)) (t : ℝ) (ht : t ∈ Icc a b) : 6.86 ≤ (z t).P := by
  have df (s) (hs : s ∈ Icc a b) :=
    ((hz.dP s hs).add (hz.dL s hs)).add ((hz.db s hs).const_mul u)
  have dg (s) (hs : s ∈ Icc a b) :=
    ((hz.dP s hs).add_const 0.21).add ((hz.dc s hs).const_mul v)
  have cf : ContinuousOn (fun s => (z s).first) (Icc a b) :=
    fun s hs => (df s hs).continuousWithinAt
  have cg : ContinuousOn (fun s => (z s).second) (Icc a b) :=
    fun s hs => (dg s hs).continuousWithinAt
  have h0 := hz.physical a (left_mem_Icc.mpr (ht.1.trans ht.2))
  have i : 7.08 ≤ (z a).first := by linarith only [hi.P.1, State.first_ge h0]
  have j : 7.08 ≤ (z a).second := by linarith only [hi.P.1, State.second_ge h0]
  have h : 7.08 ≤ (z t).second := by
    refine (four_bounds cf cg cf cg ⟨i,j,i,j⟩ ?_ t ht).2.1
    intro s hs
    have hx := hz.physical s hs
    have f : (z s).first < 7.08 → (z s).first ≤ (z s).second →
        Rising (Icc a b) (fun u' => (z u').first) s := by
      intro hk _
      have hb := State.first_rate wide hx (hd s hs)
        (by linarith only [stock_upper hz hd hi s hs])
      exact ⟨_, df s hs, by linarith only [hb, hk, State.first_ge hx, State.J_upper hx]⟩
    have g : (z s).second < 7.08 → (z s).second ≤ (z s).first →
        Rising (Icc a b) (fun u' => (z u').second) s := by
      intro hk hle
      have hh := State.second_rate hx (hd s hs) (enough_L hx hle)
      exact ⟨_, dg s hs, by linarith only [hh, hk, State.second_ge hx, State.J_upper hx]⟩
    exact ⟨f, g, f, g⟩
  have he := (hz.physical t ht).c_le
  unfold State.second v at h
  unfold eC at he
  linarith only [h, he]

theorem instantaneous (hz : Balance z (Icc a b)) (hd : Clamped z (Icc a b))
    (hi : Initial (z a)) (t : ℝ) (ht : t ∈ Icc a b) : 0.81 < (z t).J :=
  State.plenty_PA (hz.physical t ht) (PA_floor hz hd hi t ht)
    (by norm_num [vmax]) (by norm_num [vmax])

end Turnover
