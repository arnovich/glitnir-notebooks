module

public import Bridge.Close
public import Bridge.Late
public import Turnover.Steady

/-! A transient result from time zero for the deposited mathematical
model. A second theorem varies the activity of the ACC column only
after the event. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

variable {pre post : ℝ → X} {γ : ℝ}

/-- The gross integral counts the 16 PA conversions. -/
theorem Run.production (h : Run pre post) :
    796.69 ≤ produced post 600 ∧ 782.85 ≤ produced post 600 - produced post 10 :=
  post_gross h.before h.initial h.balances.2 h.event
    (fun _ ht => (h.before.inventory_bound h.initial ht).le)

/-- Each counterfactual starts from the same pre-event trajectory.
The fixed input switches to 5 and ACC activity is multiplied by γ. -/
structure Change (γ : ℝ) (pre post : ℝ → X) : Prop where
  nonnegative : 0 ≤ γ
  initial : pre 0 = start
  before : Phase 0 8000 pre
  event : post 0 = pre 8000
  after : VariantPhase γ 5 600 post

theorem Change.one : Change 1 pre post ↔ Run pre post :=
  ⟨fun h => ⟨h.initial,h.before,h.event,variant_phase_one.mp h.after⟩,
   fun h => ⟨zero_le_one,h.initial,h.before,h.event,variant_phase_one.mpr h.after⟩⟩

theorem Run.counterfactual (h : Run pre post) (hg : 0 ≤ γ) :
    ∃ z, Change γ pre z := by
  have ht : Totals (pre 0) := h.initial.symm ▸ start_totals
  obtain ⟨z,he,hz,_⟩ := variant_solution hg (by norm_num : (0 : ℝ) ≤ 5)
    (h.before 8000 (by norm_num)).1 (h.before.totals le_rfl ht 8000 (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 600)
  exact ⟨z,hg,h.initial,h.before,he,hz⟩

theorem change_exists (hg : 0 ≤ γ) : ∃ p q, Change γ p q := by
  obtain ⟨p,q,h⟩ := run_exists
  exact ⟨p,h.counterfactual hg⟩

theorem Change.unique {p q : ℝ → X} (h : Change γ pre post) (k : Change γ p q) :
    EqOn pre p (Icc 0 8000) ∧ EqOn post q (Icc 0 600) := by
  have he := (system_regular (le_refl 0)).unique h.before k.before (h.initial.trans k.initial.symm)
  exact ⟨he,h.after.unique k.after h.nonnegative (by norm_num)
    (h.event.trans ((he (by norm_num)).trans k.event.symm))⟩

theorem Change.event_bound (h : Change γ pre post) :
    inventory (post 0) < 2740 :=
  h.event.symm ▸ h.before.inventory_bound h.initial (by norm_num : (8000 : ℝ) ∈ Icc 0 8000)

theorem Change.production (h : Change γ pre post) :
    796.69 ≤ produced post 600 ∧ 782.85 ≤ produced post 600 - produced post 10 := by
  have ht : Totals (pre 0) := h.initial.symm ▸ start_totals
  have he := h.before.totals le_rfl ht 8000 (by norm_num)
  exact post_gross h.before h.initial (h.after.balance h.nonnegative (by norm_num) (h.event.symm ▸ he))
    h.event (fun _ ht => (h.before.inventory_bound h.initial ht).le)

/-- In the absence of ACC turnover a direct depletion estimate
bounds the combined FabH and FabB integrals during seconds 10–600. -/
theorem Change.stopped (h : Change 0 pre post) :
    796.69 ≤ produced post 600 ∧ 782.85 ≤ produced post 600 - produced post 10 ∧
    (∫ t in (10 : ℝ)..600, fabTotal (post t)) ≤ 0.00005 :=
  post_late h.before h.initial h.after h.event
    (fun _ ht => (h.before.inventory_bound h.initial ht).le)

theorem Change.from_balance (h : Change γ pre post) {x : State}
    (hx : x.Physical) (hb : x.B = x.removal) (hj : x.J = x.removal) :
    0.9 * 600 * x.J < produced post 600 ∧
    0.9 * 590 * x.J < produced post 600 - produced post 10 := by
  have hr := (balanced_ceiling hx hb hj).2
  obtain ⟨hg,hl⟩ := h.production
  constructor <;> linarith only [hr,hg,hl]

end Bridge
