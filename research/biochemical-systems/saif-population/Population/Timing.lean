import Population.ReferenceEdge

/-! # The signal near the classification boundary

The threshold change occurs at least 0.006 before the decision.
The initial transfer into occupied sites therefore has time to affect
the total. Even for a pure total readout the signal near this edge
has a positive lower bound proportional to the timing difference.
-/

namespace Population
open SAIF Sampling Set
noncomputable section

namespace Crossing
variable {l c T a b u k : ℝ} (w : Crossing l c T)
include w

theorem interior_margin : 3/500 ≤ c-l ∧ 3/500 ≤ T-c := by
  have lt := (w.left.trans w.right).le
  have low := (w.order w.endpt (left_mem_Icc.mpr lt) w.cut w.left.le).1.2
  have high := (w.order w.endpt w.cut (right_mem_Icc.mpr lt) w.right.le).1.2
  exact ⟨by linarith only [low,w.first,w.boundary],by linarith only [high,w.last.1,w.boundary]⟩

private theorem unloaded_floor (hu : u ∈ Icc l T) : 167/100 ≤ free u T := by
  have ht := w.sub (right_mem_Icc.mpr (hu.1.trans hu.2))
  have change := unloaded_change ht (s := u) ⟨w.start.trans hu.1,hu.2⟩
  unfold base at change
  linarith only [w.last.1,w.width,hu.1,change]

private theorem transfer (ha : a ∈ Icc l T) (hu : u ∈ Icc a T) :
    2*(u-a) ≤ occupied u a := by
  have ht := right_mem_Icc.mpr (ha.1.trans ha.2)
  have r := w.pair ha ht ha.2
  have sub : Icc a T ⊆ Icc a (100 : ℝ) := Icc_subset_Icc le_rfl w.stop
  have start : path a a 4 = 0 := le_antisymm
    (r.hx.before a (right_mem_Icc.mpr r.ha.1) 4).2 (r.hx.before a (right_mem_Icc.mpr r.ha.1) 4).1
  have bound : ∀ t ∈ Icc a T, 2*(t-a) - path a t 4 ≤ 0 := by
    refine ceiling (d := fun t => 2*1 - field 2 (path a t) 4) (by simp [start]) ?_ ?_
    · intro t h
      exact (((hasDerivWithinAt_id t (Icc a T)).sub_const a).const_mul 2).sub
        ((hasDerivWithinAt_pi.mp (r.hx.run.right t (sub h)) 4).mono sub)
    intro t h _
    have good : t ∈ Icc (0 : ℝ) T := ⟨r.ha.1.trans h.1,h.2⟩
    have occ : occupied t T = 0 :=
      le_antisymm (r.hy.before t good 4).2 (r.hy.before t good 4).1
    have cmp := w.order good ha ht ha.2
    have low : 7/5 ≤ free t a := by
      linarith only [w.unloaded_floor ⟨ha.1.trans h.1,h.2⟩,ha.1,w.width,cmp.1.2]
    have hi : occupied t a ≤ 13/50 := by linarith only [occ,cmp.2.2,ha.1,w.width]
    have prod := mul_le_mul low
      (show 87/50 ≤ 2-occupied t a by linarith only [hi]) (by norm_num)
      (by linarith only [low])
    change 2*1 - (free t a * (2-occupied t a) - occupied t a - occupied t a/5) ≤ _
    linarith only [hi,prod]
  exact sub_nonpos.mp (bound u hu)

private theorem held (ha : a ∈ Icc l T) (hb : b ∈ Icc l T) (ab : a ≤ b)
    (hu : u ∈ Icc a T) (half : b-a ≤ 2*(u-a)) : b-a ≤ C (path a) (path b) u := by
  have r := w.pair ha hb ab
  rcases le_total u b with early | late
  · have zero : path b u 4 ≤ 0 := (r.hy.before u ⟨r.ha.1.trans hu.1,early⟩ 4).2
    unfold C
    have low : 2*(u-a) ≤ path a u 4 := w.transfer ha hu
    linarith only [low,zero,half]
  have zero : path b b 4 ≤ 0 := (r.hy.before b (right_mem_Icc.mpr r.hb.1) 4).2
  have hist := (r.restrict hu.2).history (show b ∈ Icc a u from ⟨ab,late⟩)
  have low : 2*(b-a) ≤ path a b 4 := w.transfer ha ⟨ab,hb.2⟩
  unfold C at hist ⊢
  linarith only [hist,low,zero]

private theorem scale (kn : 0 ≤ k) (ha : a ∈ Icc l T) (hb : b ∈ Icc l T) (ac : a ≤ c)
    (ab : a ≤ b) : report (1+k) T a - report (1+k) T b ∈
      Icc ((k+9/5000)*(b-a)) ((k+1/5)*(26/5)*(b-a)) := by
  have r := w.pair ha hb ab
  have ht := right_mem_Icc.mpr ha.2
  let t := T-3/1000
  have time : t ∈ Icc a T := by
    unfold t
    exact ⟨by linarith only [ac,w.interior_margin.2],by linarith⟩
  have mid := w.held ha hb ab time (by unfold t; linarith only [ac,w.interior_margin.2,hb.2])
  have now := w.held ha hb ab ht (by linarith only [ha.2,hb.2])
  have head : 4/5 * (b-a) ≤ path b t 1-path a t 1 := by
    linarith only [mid,r.orderRatio time,free_gap (path a) (path b) t]
  have wait := r.delay time (show (3/1000 : ℝ) ∈ Ioc 0 (1/10) by norm_num)
    (by unfold t; ring)
  unfold gain at wait
  have eq : report (1+k) T a - report (1+k) T b =
      Q (path a) (path b) T + k*C (path a) (path b) T := by
    unfold report free occupied Q Readout.total C
    ring
  rw [eq]
  have hi := r.occBound T ht
  exact ⟨by linarith only [ab,wait,head,mul_le_mul_of_nonneg_left now kn],
    by linarith only [hi,r.orderRatio ht,mul_le_mul_of_nonneg_left hi kn]⟩

/-- Timing bounds around the actual change giving free level 1.8. -/
theorem score_timing (kn : 0 ≤ k) (ha : a ∈ Icc l T) :
    |score k c T a| ∈ Icc ((k+9/5000)*|a-c|) ((k+1/5)*(26/5)*|a-c|) := by
  rcases le_total c a with later | earlier
  · have pos := (w.score_order kn).monotoneOn w.cut ha later
    rw [score_zero] at pos
    rw [abs_of_nonneg pos,abs_of_nonneg (sub_nonneg.mpr later)]
    exact w.scale kn w.cut ha le_rfl later
  have neg := (w.score_order kn).monotoneOn ha w.cut earlier
  rw [score_zero] at neg
  rw [abs_of_nonpos neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr earlier)]
  unfold score
  rw [neg_sub]
  exact w.scale kn ha w.cut earlier earlier

end Crossing
end
end Population
