module

public import Bridge.FiniteCurves
public import Bridge.FiniteService
public import Bridge.Recovery
public import Bridge.Pieces

/-!
# An upper bound for stored LPA and PA

The saturated progress curve remains unchanged. The stronger lower
bound on unsaturated progress increases the PL fraction of the inventory.
No monotonicity of inventory is needed at the two joins.
-/

@[expose] public section
noncomputable section
namespace Bridge.FiniteCurves
open Turnover Set

variable {x : X} {u d w y t : ℝ} {z : ℝ → X}

theorem clears_rate (hw : 0 ≤ w) (hy : 0 ≤ y) (hc : clears w d y) :
    demand w d < 2.799*y / (14+y) := by
  rw [lt_div_iff₀ (by positivity)]
  have hp : 0 < 1+w/1200 := by positivity
  apply lt_of_mul_lt_mul_right _ hp.le
  unfold demand fastB
  have he : d * (4.4881 / (1 + w/1200)) * (1+w/1200) = d * 4.4881 := by
    field_simp
  unfold clears at hc
  linarith only [hc, congrArg (· * (14+y)) he]

def Valid (x : X) (u d : ℝ) : Prop :=
  ∃ s w m n, Test (inventory x) s u d w m n ∧ s ≤ zs x ∧
    (w = 0 ∨ w = mean s u) ∧ unused x ≤ m ∧ luCost x ≤ n

theorem Valid.capacity (hv : Valid x u d) (h : Feasible x) (hu : u ≤ zu x) :
    inventory x ≤ stock x + 737 := by
  obtain ⟨s,w,_,_,hp,hs,hw,_⟩ := hv
  have hb : w ≤ stock x := by
    rcases hw with rfl | rfl
    · exact stock_nonneg h.pos
    · exact progress_floor hs hu hp.order
  linarith only [hb,hp.stock]

theorem Valid.rises (hv : Valid x u d) (h : Feasible x) (hu : zu x = u) :
    d * ((warm x).B - (warm x).removal) < ju x - growth * stock x := by
  obtain ⟨s,w,m,n,hp,hs,hw,hm,hn⟩ := hv
  have hb : w ≤ stock x := by
    rcases hw with rfl | rfl
    · exact stock_nonneg h.pos
    · exact progress_floor hs hu.ge hp.order
  have ha := abundant_uu h hn hu hs hp.order hp.gap
  have hj := service_joint h ha hm hu hp.amount
  exact rate_below h hp.pos hb hp.speed
    ((clears_rate hp.pos hp.amount hp.checkW).trans_le hj)
    ((clears_rate h.inventory_pos hp.amount hp.checkT).trans_le hj)

/-- The state and the four previously established comparison estimates. -/
structure Bounds (x : X) : Prop where
  feasible : Feasible x
  total : inventory x ≤ 2740
  saturated : goalS (inventory x) ≤ zs x
  available : unused x ≤ 437 ∧ unused x ≤ 135 + 0.274 * inventory x
  allocation : luCost x ≤ min 451 (152 + 0.238 * inventory x)

theorem Bounds.early_ok (h : Bounds x) (hl : 186 ≤ inventory x) (hu : inventory x ≤ 400) :
    Valid x (early (inventory x)) 0.533 := by
  refine ⟨_,_,_,_, first_range hl hu, ?_, Or.inl rfl, h.available.2, (le_min_iff.mp h.allocation).2⟩
  have hs := h.saturated
  rw [goalS_left (by linarith only [hu])] at hs
  exact le_trans (le_max_left _ _) hs

theorem Bounds.middle_ok (h : Bounds x) (hl : 400 ≤ inventory x) (hu : inventory x ≤ 1750) :
    Valid x (middle (inventory x)) (slope (inventory x)) := by
  have hs := h.saturated
  rw [goalS_left (by linarith only [hu])] at hs
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨hm,hn⟩ := le_min_iff.mp h.allocation
  rcases le_total (inventory x) 1102 with h₁ | h₁
  · exact ⟨_,_,_,_, second_range hl h₁, ha, Or.inr rfl, h.available.2, hn⟩
  rcases le_total (inventory x) 1403 with h₂ | h₂
  · exact ⟨_,_,_,_, third_range h₁ h₂, ha, Or.inr rfl, h.available.1, hm⟩
  exact ⟨_,_,_,_, fourth_range h₂ hu, hb, Or.inr rfl, h.available.1, hm⟩

theorem Bounds.late_ok (h : Bounds x) (hl : 1750 ≤ inventory x) :
    Valid x (late (inventory x)) 1 := by
  refine ⟨_,_,_,_, fifth_range hl h.total, ?_, Or.inr rfl, h.available.1,
    (le_min_iff.mp h.allocation).1⟩
  apply le_trans _ h.saturated
  rcases le_total (inventory x) 2000 with h₁ | h₁
  · rw [goalS_left h₁, lowS]
    apply le_trans _ (le_max_right _ _)
    unfold lowB
    linarith only [h₁]
  · rw [goalS_right h₁]
    exact (recovery_ranges h₁ h.total).saturated

theorem Bounds.stock_bound (h : Bounds x) (hr : target (inventory x) ≤ zu x) :
    inventory x ≤ stock x + 737 := by
  rcases le_total (inventory x) 186 with hi | hi
  · linarith only [hi, stock_nonneg h.feasible.pos]
  rcases le_total (inventory x) 400 with he | he
  · rw [target_early he] at hr
    exact (h.early_ok hi he).capacity h.feasible hr
  rcases le_total (inventory x) 1750 with hm | hm
  · rw [target_middle he hm] at hr
    exact (h.middle_ok he hm).capacity h.feasible hr
  rw [target_late hm] at hr
  exact (h.late_ok hm).capacity h.feasible hr

theorem Bounds.fails (h : Bounds (z t)) (ht : t ∈ Icc 0 8000) (hp : 0 < t)
    (hd : HasDerivWithinAt z (field (system 0) (z t)) (Icc 0 8000) t)
    (he : zu (z t) = target (inventory (z t))) :
    FailsLeft (fun a => zu (z a) - target (inventory (z a))) t := by
  have hi := inventory_deriv hd
  have hz := zu_deriv hd h.feasible.absent
  have ha := left_tendsto ht hp hi.continuousWithinAt
  refine fails_across (a := 400) (f := fun a => zu (z a)) (l := early) (r := after) ha ?_ ?_
  · intro hu
    rw [target_early hu] at he
    have hl : 186 ≤ inventory (z t) := by
      unfold early at he
      linarith only [he, h.feasible.zu_initial]
    exact fails_branch ht hp hz hi (early_deriv _) ((h.early_ok hl hu).rises h.feasible he) he
  intro hl
  refine fails_across (a := 1750) (f := fun a => zu (z a)) (l := middle) (r := late) ha ?_ ?_
  · intro hu
    rw [target_middle hl hu] at he
    exact fails_branch ht hp hz hi (middle_deriv _) ((h.middle_ok hl hu).rises h.feasible he) he
  · intro hu
    rw [target_late hu] at he
    exact fails_branch ht hp hz hi (late_deriv _) ((h.late_ok hu).rises h.feasible he) he

theorem unused_stock (hz : Phase 0 8000 z) (h0 : z 0 = start)
    (he : ∀ a ∈ Icc 0 8000, Bounds (z a)) (ht : t ∈ Icc 0 8000) :
    inventory (z t) ≤ stock (z t) + 737 := by
  let f (_ : Unit) (a : ℝ) := zu (z a) - target (inventory (z a))
  have hc : ContinuousOn (f ()) (Icc 0 8000) := by
    intro a ha
    have hd := (hz a ha).2
    exact (zu_deriv hd (he a ha).feasible.absent).continuousWithinAt.sub
      (target_continuous.continuousAt.comp_continuousWithinAt
        (inventory_deriv hd).continuousWithinAt)
  have hi : 0 < f () 0 := by
    have hs : inventory start = 0 := by
      simp [inventory, stock, warm, view, State.P, State.L, start]
    have hu := (he 0 (by norm_num)).feasible.zu_initial
    rw [h0,hs] at hu
    unfold f
    rw [h0, hs, target_early (by norm_num)]
    unfold early
    linarith only [hu]
  have hh := first_contact_left f (fun _ => hc) (fun _ => hi)
    (fun a ha hp _ _ h => (he a ha).fails ha hp (hz _ ha).2 (sub_eq_zero.mp h)) t ht ()
  exact (he t ht).stock_bound (sub_nonneg.mp hh.le)

end Bridge.FiniteCurves
