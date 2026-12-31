module

public import Bridge.Backlog
public import Bridge.Depletion
public import Bridge.Moving
public import Turnover.Supply

/-!
# Production after malonyl depletion

The pre-event inventory combines PL with both upstream precursors.
A crude bound on total PA turnover during the first ten seconds then
suffices to control PL at the start of the remaining 590 seconds.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

theorem max_conversion {x : State} (hx : x.Physical) : x.J ≤ 32 := by
  apply le_trans (b := ∑ _ : Fin 16, (2 : ℝ))
  · apply Finset.sum_le_sum
    intro i _
    have hl := hx.p i
    have hu : x.p i / (10 + x.p i) ≤ 1 := by
      rw [div_le_iff₀ (by linarith only [hl])]
      linarith only
    exact (mul_le_of_le_one_right (by norm_num [vmax]) hu).trans (by norm_num [vmax])
  · norm_num

theorem conversion_bound {x : State} (hx : x.Physical) : x.J ≤ 0.2 * x.P := by
  unfold State.P State.J
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hl := hx.p i
  rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hl])]
  unfold vmax
  linarith only [hl,sq_nonneg (x.p i)]

/-- Large PL leaves too little PA to replace dilution. -/
theorem stock_cap {T : ℝ} {z : ℝ → State} (hz : Balance z (Icc 0 T))
    (h0 : (z 0).W ≤ 2732)
    (hv : ∀ t ∈ Icc 0 T, (z t).W + (z t).P + (z t).L ≤ 2740.1)
    (t : ℝ) (ht : t ∈ Icc 0 T) : (z t).W ≤ 2732 := by
  have d (s) (hs : s ∈ Icc 0 T) := (hz.dW s hs).const_sub 2732
  have init : 0 ≤ 2732 - (z 0).W := sub_nonneg.mpr h0
  have rise (s) (hs : s ∈ Icc 0 T) (hh : 2732 - (z s).W < 0) :
      Rising (Icc 0 T) (fun u => 2732 - (z u).W) s := by
    have hx := hz.physical s hs
    refine ⟨_, d s hs, ?_⟩
    unfold State.removal growth
    linarith only [hh, hv s hs, conversion_bound hx, State.L_nonneg _ hx]
  exact sub_nonneg.mp
    (one_bound (fun s hs => (d s hs).continuousWithinAt) init rise t ht)

theorem feedback_cap {x : State} (hx : x.Physical) (hw : 2412 ≤ x.W) : x.B ≤ 1.497 := by
  unfold State.B
  apply le_trans (b := kB * ki / (ki + 2412) * eB)
  · apply mul_le_mul _ hx.b_le hx.b (by norm_num [kB,ki])
    exact div_le_div_of_nonneg_left (by norm_num [kB,ki]) (by norm_num [ki])
      (add_le_add_right hw _)
  · norm_num [kB,ki,eB]

theorem first_seconds {z : ℝ → State} (hz : Balance z (Icc 0 600)) :
    Balance z (Icc 0 10) := by
  have hs : Icc (0 : ℝ) 10 ⊆ Icc 0 600 := Icc_subset_Icc_right (by norm_num)
  exact ⟨fun t ht => hz.physical t (hs ht), fun t ht => (hz.db t (hs ht)).mono hs,
    fun t ht => (hz.dc t (hs ht)).mono hs, fun t ht => (hz.dL t (hs ht)).mono hs,
    fun t ht => (hz.dP t (hs ht)).mono hs, fun t ht => (hz.dW t (hs ht)).mono hs,
    fun t ht => (hz.dG t (hs ht)).mono hs⟩

/-- If PL reached 2732 at 10 s, conversion capacity alone requires
PL to have been above 2412 + 32t. The associated growth loss keeps
the inventory within 0.1 µM of its initial upper bound. -/
theorem keep_stock {z : ℝ → State} (hz : Balance z (Icc 0 600))
    (h0 : (z 0).W ≤ 2732) (hv : (z 0).W + (z 0).P + (z 0).L ≤ 2740) :
    (z 10).W ≤ 2732 := by
  by_contra! h
  have hb := first_seconds hz
  have hw (s) (hs : s ∈ Icc (0 : ℝ) 10) : 2412 + 32*s ≤ (z s).W := by
    have hsub : Icc s 10 ⊆ Icc 0 10 := Icc_subset_Icc_left hs.1
    have d (t) (ht : t ∈ Icc s 10) :
        HasDerivWithinAt (fun u => (z u).W - 32*u)
          ((z t).J - (z t).removal - 32) (Icc s 10) t :=
      (((hb.dW t (hsub ht)).mono hsub).fun_sub
        ((hasDerivWithinAt_id t _).const_mul 32)).congr_deriv (by simp)
    have hq (t) (ht : t ∈ Icc s 10) : (z t).J - (z t).removal - 32 ≤ 0 := by
      have hx := hb.physical t (hsub ht)
      have hr : 0 ≤ (z t).removal := mul_nonneg (by norm_num [growth]) hx.W
      linarith only [hr, max_conversion hx]
    have hm := decreasing d hq 10 (right_mem_Icc.mpr hs.2)
    linarith only [hm,h]
  have d (t) (ht : t ∈ Icc (0 : ℝ) 10) :
      HasDerivWithinAt (fun s => (z s).W + (z s).P + (z s).L - 0.05*s + 0.009*s^2)
        ((z t).B - (z t).removal - 0.05 + 0.018*t) (Icc 0 10) t := by
    have ht' := (hasDerivAt_id' t).hasDerivWithinAt (s := Icc (0 : ℝ) 10)
    apply (((((hb.dW t ht).fun_add (hb.dP t ht)).fun_add (hb.dL t ht)).fun_sub
      (ht'.const_mul 0.05)).fun_add ((ht'.pow 2).const_mul 0.009)).congr_deriv
    ring
  have hq (t) (ht : t ∈ Icc (0 : ℝ) 10) :
      (z t).B - (z t).removal - 0.05 + 0.018*t ≤ 0 := by
    have hf := feedback_cap (hb.physical t ht) (by linarith only [hw t ht,ht.1])
    unfold State.removal growth
    linarith only [hf, hw t ht, ht.1]
  have hi (s) (hs : s ∈ Icc (0 : ℝ) 10) : (z s).W + (z s).P + (z s).L ≤ 2740.1 := by
    have hm := decreasing d hq s hs
    linarith only [hm,hv,sq_nonneg (s-3),hs.1]
  exact (not_le.mpr h) (stock_cap hb h0 hi 10 (by norm_num))

theorem late_balance {z : ℝ → State} (hz : Balance z (Icc 0 600)) :
    Balance z (Icc 10 600) := by
  have hs : Icc (10 : ℝ) 600 ⊆ Icc 0 600 := Icc_subset_Icc_left (by norm_num)
  exact ⟨fun t ht => hz.physical t (hs ht), fun t ht => (hz.db t (hs ht)).mono hs,
    fun t ht => (hz.dc t (hs ht)).mono hs, fun t ht => (hz.dL t (hs ht)).mono hs,
    fun t ht => (hz.dP t (hs ht)).mono hs, fun t ht => (hz.dW t (hs ht)).mono hs,
    fun t ht => (hz.dG t (hs ht)).mono hs⟩

/-- Pre-event inventory control is carried through the event. The
post-event balance assumes a clamped donor. ACC activity does not
enter the post-event production estimate. -/
theorem post_gross {pre z : ℝ → X} (hp : Phase 0 8000 pre) (h0 : pre 0 = start)
    (hb : Balance (trace 5 z) (Icc 0 600)) (he : z 0 = pre 8000)
    (hv : ∀ t ∈ Icc 0 8000, inventory (pre t) ≤ 2740) :
    796.69 ≤ produced z 600 ∧ 782.85 ≤ produced z 600 - produced z 10 := by
  have ht : Totals (pre 0) := h0.symm ▸ start_totals
  have before := hp.balance le_rfl ht
  have startstock : (trace 0 pre 0).W ≤ 2732 := by
    change stock (pre 0) ≤ 2732
    rw [h0]
    norm_num [stock, start]
  have cap (s) (hs : s ∈ Icc 0 8000) :
      (trace 0 pre s).W + (trace 0 pre s).P + (trace 0 pre s).L ≤ 2740.1 :=
    (hv s hs).trans (by norm_num)
  have hw : (trace 5 z 0).W ≤ 2732 := by
    change stock (z 0) ≤ 2732
    rw [he]
    exact stock_cap before startstock cap 8000 (by norm_num)
  have hw' : (trace 5 z 10).W ≤ 2732 := by
    apply keep_stock hb hw
    change inventory (z 0) ≤ 2740
    rw [he]
    exact hv 8000 (by norm_num)
  have hd : Clamped (trace 5 z) (Icc 0 600) := fun _ _ => rfl
  have hg : 796.69 ≤ produced z 600 - produced z 0 := ten_minutes_2732 hb hd hw
  rw [produced_zero,sub_zero] at hg
  exact ⟨hg, last_minutes_2732 (late_balance hb) (fun _ _ => rfl) hw'⟩

/-- Under a complete ACC shutdown, a large cumulative gross production
coexists with at most 0.00005 µM of new malonyl-consuming reactions on
the same 590 s interval. -/
theorem post_late {pre z : ℝ → X} (hp : Phase 0 8000 pre) (h0 : pre 0 = start)
    (hz : VariantPhase 0 5 600 z) (he : z 0 = pre 8000)
    (hv : ∀ t ∈ Icc 0 8000, inventory (pre t) ≤ 2740) :
    796.69 ≤ produced z 600 ∧ 782.85 ≤ produced z 600 - produced z 10 ∧
    (∫ t in (10 : ℝ)..600, fabTotal (z t)) ≤ 0.00005 := by
  have ht : Totals (pre 0) := h0.symm ▸ start_totals
  have hb := hz.balance le_rfl (by norm_num)
    (he.symm ▸ hp.totals le_rfl ht 8000 (by norm_num))
  have hg := post_gross hp h0 hb he hv
  exact ⟨hg.1, hg.2, (post_depletion hp h0 hz he).2.2⟩

end Bridge
