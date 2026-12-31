module

public import Bridge.PeakRows
public import Bridge.Transient

/-! Initial choices of the reference line that cover every reachable
state at the donor switch. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

variable {x : X}

theorem Enclosed.early (h : Enclosed x) (hx : Feasible x) (hu : inventory x ≤ 2000) :
    (2*lowS (inventory x)+5*lowU (inventory x))/7 ≤ stock x := by
  have hs := h.s
  have hv := h.u
  rw [goalS_left hu] at hs
  rw [goalU_left hu] at hv
  obtain ⟨_,_,_,_,_,ha⟩ := active_low (inventory x)
  obtain ⟨_,_,p⟩ := low_profile hx.inventory_pos hu _ _ ha
  exact progress_floor hs hv p.order

theorem Enclosed.peak (h : Enclosed x) (hx : Feasible x) :
    ∃ k ∈ Icc (0 : ℝ) 2300, k ≤ stock x ∧ inventory x + budget k ≤ 2870 := by
  rcases le_total (inventory x) 700 with hi | hl
  · have hb : budget 0 ≤ 2170 := by norm_num [budget,driftPL,line,speed]
    exact ⟨0,by norm_num,stock_nonneg hx.pos,by linarith only [hi,hb]⟩
  rcases le_total (inventory x) 1400 with hi | hm
  · obtain ⟨hh,hk⟩ := row_one hl hi
    have hc := h.early hx (by linarith only [hi])
    have hv : lowA (inventory x) ≤ lowS (inventory x) := le_max_left _ _
    have ht : 0.66*inventory x-390 ∈ Icc (0 : ℝ) 2300 := by
      constructor <;> linarith only [hl,hi]
    exact ⟨_,ht,by linarith only [hk,hc,hv],scalar_budget ht hh⟩
  rcases le_total (inventory x) 2000 with hi | hq
  · obtain ⟨hh,hk⟩ := row_two hm hi
    have hc := h.early hx hi
    have hv : lowB (inventory x) ≤ lowS (inventory x) := le_max_right _ _
    have ht : inventory x-880 ∈ Icc (0 : ℝ) 2300 := by
      constructor <;> linarith only [hm,hi]
    exact ⟨_,ht,by linarith only [hk,hc,hv],scalar_budget ht hh⟩
  rcases le_total (inventory x) 2320 with hi | hr
  · obtain ⟨hh,hk⟩ := row_three hq hi
    have ht : 1.37*inventory x-1610 ∈ Icc (0 : ℝ) 2300 := by
      constructor <;> linarith only [hq,hi]
    exact ⟨_,ht,hk.trans (h.upper hq),scalar_budget ht hh⟩
  obtain ⟨hh,hk⟩ := row_four hr h.total
  have ht : 1.70*inventory x-2385 ∈ Icc (0 : ℝ) 2300 := by
    constructor <;> linarith only [hr,h.total]
  exact ⟨_,ht,hk.trans (h.upper hq),scalar_budget ht hh⟩

variable {pre post : ℝ → X} {γ : ℝ}

theorem Change.balance (h : Change γ pre post) : Balance (trace 5 post) (Icc 0 600) := by
  have ht : Totals (pre 0) := h.initial.symm ▸ start_totals
  have he := h.before.totals le_rfl ht 8000 (by norm_num)
  exact h.after.balance h.nonnegative (by norm_num) (h.event.symm ▸ he)

theorem Change.stock_peak (h : Change γ pre post) (t : ℝ) (ht : t ∈ Icc 0 600) :
    stock (post t) ≤ 2870 := by
  have h₀ : (8000 : ℝ) ∈ Icc 0 8000 := by norm_num
  have he : Enclosed (post 0) := h.event.symm ▸ h.before.enclosed h.initial h₀
  have hx : Feasible (post 0) := h.event.symm ▸ h.before.feasible h.initial h₀
  obtain ⟨k,hk,hw,hv⟩ := he.peak hx
  exact (peak_budget h.balance (fun _ _ => rfl) hk hw ht).trans hv

end Bridge
