module

public import Bridge.Envelope

/-! Strict comparison at a progress boundary. The lower saturated
profile is a maximum, so a single active smooth branch suffices there. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set Filter Topology

structure Supported (x : X) (s u ds du : ℝ) : Prop where
  sat : zs x = s →
    ds*((warm x).B - (warm x).removal) < js x - growth * stock x
  unsat : zu x = u →
    du*((warm x).B - (warm x).removal) < ju x - growth * stock x

variable {x : X} {t : ℝ} {z : ℝ → X} {ds du : ℝ}

theorem active_low (y : ℝ) :
    ∃ (g : ℝ → ℝ) (d : ℝ), (∀ a, g a ≤ lowS a) ∧ g y = lowS y ∧
    HasDerivAt g d y ∧
    ((lowS y = lowA y ∧ d = 0.55 ∧ lowB y ≤ lowA y) ∨
     (lowS y = lowB y ∧ d = 0.955 ∧ lowA y ≤ lowB y)) := by
  rcases le_total (lowB y) (lowA y) with h | h
  · exact ⟨lowA,0.55,fun _ => le_max_left _ _,(max_eq_left h).symm,lowA_deriv y,
      Or.inl ⟨max_eq_left h,rfl,h⟩⟩
  · exact ⟨lowB,0.955,fun _ => le_max_right _ _,(max_eq_right h).symm,lowB_deriv y,
      Or.inr ⟨max_eq_right h,rfl,h⟩⟩

variable (hz : Phase 0 8000 z) (h0 : z 0 = start) (ht : t ∈ Icc 0 8000) (e : Enclosed (z t))

include hz h0 ht e in
theorem lower_supported (hi : inventory (z t) ≤ 2000) :
    ∃ (g : ℝ → ℝ) (d : ℝ), (∀ a, g a ≤ lowS a) ∧ g (inventory (z t)) = lowS (inventory (z t)) ∧
    HasDerivAt g d (inventory (z t)) ∧ Supported (z t) (lowS (inventory (z t)))
      (lowU (inventory (z t))) d (lowDu (inventory (z t))) := by
  have h := hz.feasible h0 ht
  obtain ⟨g,d,hg,he,hd,ha⟩ := active_low (inventory (z t))
  obtain ⟨w,hw,p⟩ := low_profile h.inventory_pos hi _ _ ha
  have hs := e.s
  have hu := e.u
  rw [goalS_left hi] at hs
  rw [goalU_left hi] at hu
  have hw' : w ≤ stock (z t) := by
    rcases hw with rfl | rfl
    · exact stock_nonneg h.pos
    · exact progress_floor hs hu p.order
  obtain ⟨cs,cu⟩ := hz.early_costs h0 ht
  exact ⟨g,d,hg,he,hd,p.s_rises h hw' cs,fun hh => p.u_rises h hw' cu hh hs⟩

include hz h0 ht e in
theorem upper_supported (hi : 2000 ≤ inventory (z t)) :
    Supported (z t) (highS (inventory (z t))) (highU (inventory (z t)))
      (highDs (inventory (z t))) (highDu (inventory (z t))) := by
  have h := hz.feasible h0 ht
  have hu : inventory (z t) ≤ 2740 := by linarith only [e.total]
  have p := high_profile hi hu
  have hs := e.s
  rw [goalS_right hi] at hs
  obtain ⟨cs,cu⟩ := late_costs h (hz.backlog h0 ht) hi hu (e.backlog hi)
  exact ⟨p.s_rises h (e.upper hi) cs,fun hh => p.u_rises h (e.upper hi) cu hh hs⟩

end Bridge
