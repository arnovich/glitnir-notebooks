import OrbitLoss.Bounds

/-!
# Attaining every energy between the bounds

For a fixed loss Q use a pulse of width Q/K centered on the window. For
the other endpoint leave the middle unused and spend the same total Q
at both ends combined. In the plane of the scaled eccentricity vector
both results lie on the same ray. Convex mixing before taking the squared
norm therefore fills the interval. Positivity of inverse radius is checked
separately for the whole motion.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {W K Q E A B : ℝ}

/-- The endpoint is in the direction of the arc midpoint. -/
def OnRay (W K Q A : ℝ) : Prop :=
  ∃ q y p, Capped W K id q ∧ Motion W (fun _ => 1) q y p ∧ q W = Q ∧
    y W + Q = A * cos (W/2) ∧ p W = A * sin (W/2)

/-- A full-rate pulse centered at W/2. -/
theorem middle_pulse (hK : 0 < K) (hQ : 0 ≤ Q) (hc : Q ≤ K * W) :
    OnRay W K Q (ceilingAmp K Q) := by
  let a := W/2 - Q / (2*K)
  let b := W/2 + Q / (2*K)
  have hz : 0 ≤ Q / (2*K) := by positivity
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < 2*K)).mpr (by linarith))
  have hab : a ≤ b := by unfold a b; linarith
  have hb : b ≤ W := by unfold b; unfold a at ha; linarith
  have he : K * (b - a) = Q := by unfold b a; field_simp; ring
  have hs : (W - a + (W - b)) / 2 = W/2 := by unfold a b; ring
  have hd : (W - a - (W - b)) / 2 = Q / (2*K) := by unfold a b; ring
  obtain ⟨hq,hy,hp⟩ := packet_finished (K := K) hab hb
  refine ⟨packet K a b, packetY K a b, packetP K a b, (unit_sweep W).packet_cap hK.le ha hab,
    (unit_sweep W).packet_motion K ha hab, hq.trans he, ?_, ?_⟩
  · rw [he, sin_sub_sin, hs, hd] at hy
    rw [hy,ceilingAmp]
    ring
  · rw [← neg_sub, cos_sub_cos, hs, hd] at hp
    rw [hp,ceilingAmp]
    ring

/-- Two equal pulses, one at each end. -/
theorem end_pulses (hK : 0 < K) (hQ : 0 ≤ Q) (hc : Q ≤ K * W) :
    OnRay W K Q (floorAmp K W Q) := by
  obtain ⟨q,y,p,d,m,hq,hy,hp⟩ := middle_pulse hK (sub_nonneg.mpr hc) (sub_le_self (K*W) hQ)
  have hs : sin W = 2 * sin (W/2) * cos (W/2) := by
    simpa only [show 2 * (W/2) = W by ring] using sin_two_mul (W/2)
  have hc' : cos W = cos (W/2)^2 - sin (W/2)^2 := by
    simpa only [show 2 * (W/2) = W by ring] using cos_two_mul' (W/2)
  refine ⟨_,_,_, d.unused (unit_sweep W), m.unused (unit_sweep W) K, ?_, ?_, ?_⟩
  · simp [hq]
  · dsimp [floorAmp]
    rw [hs]
    linarith
  · dsimp [floorAmp]
    rw [hp,hc']
    linear_combination -K * sin_sq_add_cos_sq (W/2)

/-- The dynamics are linear and the slope constraints are convex. -/
lemma OnRay.mix (a : OnRay W K Q A) (b : OnRay W K Q B) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) : OnRay W K Q ((1-r)*A + r*B) := by
  obtain ⟨q,y,p,d,m,hq,hy,hp⟩ := a
  obtain ⟨q',y',p',d',m',hq',hy',hp'⟩ := b
  refine ⟨_,_,_,?_,m.linear m' (1-r) r,?_,?_,?_⟩
  · refine ⟨by simp [d.start,d'.start],?_⟩
    intro s t hs hst ht
    obtain ⟨h₁,h₂⟩ := d.change hs hst ht
    obtain ⟨h₃,h₄⟩ := d'.change hs hst ht
    have hr' := sub_nonneg.mpr hr.2
    constructor
    · linarith [mul_nonneg hr' h₁, mul_nonneg hr.1 h₃]
    · linarith [mul_le_mul_of_nonneg_left h₂ hr', mul_le_mul_of_nonneg_left h₄ hr.1]
  · rw [hq,hq']
    ring
  · linear_combination (1-r) * hy + r * hy'
  · rw [hp,hp']
    ring

theorem on_ray (hK : 0 < K) (hQ : 0 ≤ Q) (hc : Q ≤ K * W)
    (hA : A ∈ Icc (floorAmp K W Q) (ceilingAmp K Q)) : OnRay W K Q A := by
  have hl := end_pulses hK hQ hc
  by_cases h : A = floorAmp K W Q
  · exact h.symm ▸ hl
  have h₁ := lt_of_le_of_ne hA.1 (Ne.symm h)
  have h₂ := sub_pos.mpr (h₁.trans_le hA.2)
  let r := (A - floorAmp K W Q) / (ceilingAmp K Q - floorAmp K W Q)
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hA.1) h₂.le,
    (div_le_one h₂).mpr (by linarith [hA.2])⟩
  have H := hl.mix (middle_pulse hK hQ hc) hr
  rwa [show (1-r) * floorAmp K W Q + r * ceilingAmp K Q = A by unfold r; field_simp; ring] at H

/-- Half a turn matters here. The terminal radial component is nonnegative,
so the final inverse radius is at least the positive remaining mass. -/
lemma OnRay.physical (a : OnRay W K Q A) (hW : W ∈ Icc 0 π) (hlt : Q < 1)
    (ha : 0 ≤ A) (he : A^2 = 2 * E + (1 - Q)^2) : Reachable W K Q E := by
  obtain ⟨q,y,p,d,m,hq,hy,hp⟩ := a
  have hc : 0 ≤ cos (W/2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,hW.1], by linarith [hW.2]⟩
  have hb : 0 < 1 + y W := by linarith [mul_nonneg ha hc]
  refine ⟨q,y,p,d,hq,m,?_,?_⟩
  · intro t ht
    have hh := m.inverse_antitone (unit_sweep W) d hW.2 ht (right_mem_Icc.mpr hW.1) ht.2
    linarith
  · rw [energy_identity,hy,hp]
    linear_combination A^2 * sin_sq_add_cos_sq (W/2) + he

/-- The complete set of physical energies, for all cumulative histories
obeying the same increment constraint and the same total loss. -/
theorem energy_range (hW : W ∈ Icc 0 π) (hK : 0 < K)
    (hQ : Q ∈ Ico 0 1) (hc : Q ≤ K * W) :
    Reachable W K Q E ↔ 2 * E ∈ Icc ((floorAmp K W Q)^2 - (1-Q)^2)
      ((ceilingAmp K Q)^2 - (1-Q)^2) := by
  constructor
  · rintro ⟨q,y,p,d,hq,m,_,he⟩
    have hh := m.energy_bounds (unit_sweep W) d hW.1 hK hW.2
    rw [hq,he] at hh
    exact hh
  · intro he
    let A := √(2 * E + (1 - Q)^2)
    have h₀ : A^2 = 2 * E + (1 - Q)^2 := sq_sqrt (by linarith [he.1, sq_nonneg (floorAmp K W Q)])
    have ah : 0 ≤ A := sqrt_nonneg _
    have hu := (amp_signs hK hW.2 hQ.1 hc).2
    have ha : A ∈ Icc (floorAmp K W Q) (ceilingAmp K Q) :=
      ⟨le_of_sq_le_sq (by linarith [he.1]) ah,le_of_sq_le_sq (by linarith [he.2]) hu⟩
    exact (on_ray hK hQ.1 hc ha).physical hW hQ.2 ah h₀

end OrbitLoss
