module

public import Bridge.ContactProgress

/-! Reachability bound from the deposited initial conditions.
No measured concentrations or differential inequalities are supplied
at the event. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set Filter Topology

variable {t : ℝ} {z : ℝ → X}
variable (hz : Phase 0 8000 z) (h0 : z 0 = start) (ht : t ∈ Icc 0 8000)

include hz h0 ht in
theorem fails_q (hp : 0 < t) (e : Enclosed (z t)) (i : Fin 4)
    (he : slack (.inr (.inr i)) (z t) = 0) :
    FailsLeft (fun a => slack (.inr (.inr i)) (z a)) t := by
  have h := hz.feasible h0 ht
  have hd := (hz t ht).2
  have hi := inventory_deriv hd
  have hq : levelQ (z t) i < 350 := by
    have hc := hz.inside h0 ht (.inl i)
    unfold margin at hc
    linarith only [hc,ht.2]
  change allowanceAt (z t) (max (inventory (z t)) 2000) - levelQ (z t) i = 0 at he
  have hl : 2000 < inventory (z t) := by
    by_contra! hsmall
    rw [max_eq_right hsmall] at he
    norm_num [allowanceAt,remaining,fraction,scale] at he
    linarith only [he,hq,Ls_nonneg h.pos]
  rw [max_eq_left hl.le] at he
  have act : Active (z t) i :=
    fun j => (e.backlog hl.le j).trans (sub_eq_zero.mp he).le
  have hr := recovery_bound h act hq hl.le (by linarith only [e.total])
    (e.upper hl.le) (sub_eq_zero.mp he).symm
  have dr := (remaining_deriv _).comp_hasDerivWithinAt t hi
  have df := (fraction_deriv _).comp_hasDerivWithinAt t hi
  have dv := (dr.add (df.mul (Ls_deriv hd h.absent))).sub (levelQ_deriv hd h i)
  have hh : FailsLeft (fun a => allowanceAt (z a) (inventory (z a)) - levelQ (z a) i) t :=
    fails_left ht hp he ⟨_,dv,hr⟩
  have htend := left_tendsto ht hp hi.continuousWithinAt
  unfold FailsLeft at *
  filter_upwards [htend.eventually (lt_mem_nhds hl),hh] with u hu hh'
  simpa only [slack,max_eq_left (show 2000 ≤ inventory (z u) from le_of_lt hu)] using hh'

include hz h0 ht in
theorem fails_face (hp : 0 < t) (e : Enclosed (z t)) (j : Face) (he : slack j (z t) = 0) :
    FailsLeft (fun a => slack j (z a)) t := by
  rcases j with _ | (_|_) | i
  · have hd := inventory_deriv (hz t ht).2
    have hr := e.no_gain (hz.feasible h0 ht) (sub_eq_zero.mp he).symm
    exact fails_left ht hp he ⟨_, hd.const_sub 2740, neg_pos.mpr (sub_neg.mpr hr)⟩
  · exact fails_u hz h0 ht hp e (sub_eq_zero.mp he)
  · exact fails_s hz h0 ht hp e (sub_eq_zero.mp he)
  · exact fails_q hz h0 ht hp e i he

include hz h0 ht in
theorem Phase.slack_pos (j : Face) : 0 < slack j (z t) :=
  first_contact_left (fun j a => slack j (z a)) (slack_continuous hz h0)
    (fun j => h0.symm ▸ slack_start j) (fun _ hs => fails_face hz h0 hs) t ht j

include hz h0 ht in
theorem Phase.enclosed : Enclosed (z t) :=
  fun j => (hz.slack_pos h0 ht j).le

include hz h0 ht in
theorem Phase.inventory_bound : inventory (z t) < 2740 :=
  sub_pos.mp (hz.slack_pos h0 ht (.inl ()))

theorem Run.event_bound {pre post : ℝ → X} (h : Run pre post) :
    inventory (post 0) < 2740 :=
  h.event.symm ▸ h.before.inventory_bound h.initial (by norm_num : (8000 : ℝ) ∈ Icc 0 8000)

end Bridge
