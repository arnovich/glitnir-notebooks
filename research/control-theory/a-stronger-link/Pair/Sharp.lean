import Pair.Coincident
import Pair.Low

/-! # The exact equal-budget curve

At a fixed common budget F up to the critical fluence, either the common
pulse or the finite shot approaches the two-budget bound arbitrarily
closely. Above the critical fluence the known unrestricted value applies. -/
namespace Chain
noncomputable section

variable {g K F : ℝ}

/-- The sharp simultaneous bound on both drives below saturation. -/
theorem equal_sharp (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (cap : F^2 ≤ 4*(g^2+K^2)) : IsLUB (joint g K F F) (envelope g K F F) := by
  refine ⟨fun _ h => equal_upper hg hK hF cap h, ?_⟩
  intro b hb
  rcases le_or_gt (4*K^2) ((F+2*g)*(F+2*g)) with line | line
  · exact (identical_sharp hg hK hF cap line).2 (fun _ hz => hb (identical_subset _ _ _ hz))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_,hz,hclose⟩ := small_witness hg hK hF line hε
  linarith only [hclose,hb hz]

/-- At the matching line, both expressions give the same population. -/
theorem meeting (hK : 0 < K)
    (h : F+2*g = 2*K) : envelope g K F F = (F/(F+2*g))^2 := by
  have hh : 4*K^2 ≤ (F+2*g)*(F+2*g) := by rw [h]; exact le_of_eq (by ring)
  rw [envelope,ite_eq_left hh,h]
  field_simp
  ring

/-- All positive, equal caps, including the plateau above threshold. -/
theorem equal_curve (hg : 0 < g) (hK : 0 < K) (hF : 0 < F) :
    let B := min F (threshold g K)
    IsLUB (joint g K F F) (envelope g K B B) := by
  have hQ := threshold_pos hg K
  have hcrit := threshold_sq g K
  dsimp only
  rcases le_total F (threshold g K) with h | h
  · rw [min_eq_left h]
    exact equal_sharp hg hK hF ((pow_le_pow_left₀ hF.le h 2).trans_eq hcrit)
  · rw [min_eq_right h]
    have he := (equal_sharp hg hK hQ hcrit.le).unique
      (saturated hg hK hQ hcrit le_rfl le_rfl)
    rw [he]
    exact saturated hg hK hQ hcrit h h

end
end Chain
