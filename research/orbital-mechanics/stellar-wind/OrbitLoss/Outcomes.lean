import OrbitLoss.TimeUniqueness

/-!
# Consequences and exact tests

At a fixed total loss π/6 and a cap 1/2 per radian, opposite signs of
energy are both possible. A different experiment caps loss per unit time
and guarantees strictly negative energy throughout a quarter period.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {W K Q T : ℝ} {q : ℝ → ℝ}

/-- The interval in the energy theorem is ordered, even at zero loss or
when the entire window must run at the cap. -/
theorem ordered_amplitudes (hw : W ∈ Icc 0 π) (hk : 0 < K) (hq : 0 ≤ Q) (hc : Q ≤ K * W) :
    floorAmp K W Q ≤ ceilingAmp K Q := by
  obtain ⟨q,y,p,d,m,he,_,_⟩ := middle_pulse hk hq hc
  have hl := m.lower_component (unit_sweep W) d hw.1 hk hw.2
  have hu := m.support (unit_sweep W) d hw.1 hk hw.2
    (α := W/2) (by change W/2 ∈ Icc 0 W; constructor <;> linarith [hw.1])
  simp only [id,he,show W - W/2 = W/2 by ring] at hl hu
  exact hl.trans hu

/-- Some admissible history gives a hyperbolic outcome precisely on
the strict side of the upper threshold. -/
theorem positive_iff (hw : W ∈ Icc 0 π) (hk : 0 < K)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ K * W) :
    (∃ E, TimeReachable W K Q E ∧ 0 < E) ↔ 1 - Q < ceilingAmp K Q := by
  obtain ⟨hl,hu⟩ := amp_signs hk hw.2 hq.1 hc
  constructor
  · rintro ⟨E,hE,hp⟩
    have hh := ((time_energy_range hw hk hq hc).mp hE).2
    by_contra! h
    linarith [pow_le_pow_left₀ hu h 2]
  · intro h
    have h₁ := pow_le_pow_left₀ hl (ordered_amplitudes hw hk hq.1 hc) 2
    refine ⟨((ceilingAmp K Q)^2 - (1-Q)^2) / 2,(time_energy_range hw hk hq hc).mpr ?_,?_⟩
    · constructor <;> linarith
    · nlinarith [hq.2]

/-- Every admissible history stays elliptic at the terminal point
precisely on the strict side of the upper threshold. -/
theorem all_negative_iff (hw : W ∈ Icc 0 π) (hk : 0 < K)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ K * W) :
    (∀ E, TimeReachable W K Q E → E < 0) ↔ ceilingAmp K Q < 1 - Q := by
  obtain ⟨hl,hu⟩ := amp_signs hk hw.2 hq.1 hc
  constructor
  · intro h
    have h₁ := pow_le_pow_left₀ hl (ordered_amplitudes hw hk hq.1 hc) 2
    have he := h (((ceilingAmp K Q)^2 - (1-Q)^2) / 2)
      ((time_energy_range hw hk hq hc).mpr (by constructor <;> linarith))
    by_contra! hn
    linarith [pow_le_pow_left₀ (sub_nonneg.mpr hq.2.le) hn 2]
  · intro h E he
    have hh := ((time_energy_range hw hk hq hc).mp he).2
    nlinarith

theorem opposite_outcomes :
    Reachable π (1/2) (π/6) (1/100) ∧ Reachable π (1/2) (π/6) (-1/100) := by
  have hh (E : ℝ) := energy_range (E := E) (right_mem_Icc.mpr pi_pos.le)
    (by norm_num : (0:ℝ) < 1 / 2) (show π/6 ∈ Ico 0 1 from ⟨by positivity,by linarith [pi_lt_d2]⟩)
    (by linarith [pi_pos])
  have hu : ceilingAmp (1/2) (π/6) = 1/2 := by norm_num [ceilingAmp,sin_pi_div_six]
  have hl : floorAmp (1/2) π (π/6) = 1 - √3/2 := by
    unfold floorAmp ceilingAmp
    rw [show (1/2 * π - π/6) / (2 * (1/2)) = π/3 by ring,sin_pi_div_three,sin_pi_div_two]
    ring
  have h₁ : (0:ℝ) ≤ 1 - √3/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₂ : (1:ℝ) - √3/2 ≤ 1/5 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg (3:ℝ)]
  have h₃ : (47:ℝ)/100 ≤ 1 - π/6 := by linarith [pi_lt_d2]
  have h₄ : (1:ℝ) - π/6 ≤ 477/1000 := by linarith [pi_gt_d2]
  rw [hh,hh,hu,hl]
  have h₅ := pow_le_pow_left₀ h₁ h₂ 2
  have h₆ := pow_le_pow_left₀ (by norm_num) h₃ 2
  have h₇ := pow_le_pow_left₀ (by linarith) h₄ 2
  constructor <;> constructor <;> linarith

theorem quarter_guarantee (ht : T ∈ Icc 0 (π/2)) (d : Capped T (1/3) id q)
    (hq : q T ≤ 51/100) :
    ∃ θ r p, Newton T θ q r p ∧
      (∀ φ R P, Newton T φ q R P → EqOn θ φ (Icc 0 T) ∧ EqOn r R (Icc 0 T) ∧ EqOn p P (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, energy₂ (q t) (r t) (p t) < -3/10000 := by
  obtain ⟨θ,r,p,n⟩ := time_solution ht (by norm_num) d (by linarith)
  refine ⟨θ,r,p,n,fun _ _ _ a => n.unique a ht d (by linarith),?_⟩
  intro t hs
  exact quarter_period (n.restrict hs.2) (d.restrict hs.2) ⟨hs.1,hs.2.trans ht.2⟩
    (by linarith [(d.change hs.1 hs.2 le_rfl).1])

/-- Feasibility at the stated loss, using a constant rate for 1.53 time units. -/
theorem fifty_one :
    ∃ θ r p, Newton (153/100) θ (fun t => t/3) r p ∧
      energy₂ (51/100) (r (153/100)) (p (153/100)) < -3/10000 := by
  have d : Capped (153/100) (1/3) id (fun t => t/3) := by
    refine ⟨by norm_num,?_⟩
    intro s t _ h _
    simp only [id]
    constructor <;> linarith
  have ht : (153:ℝ)/100 ∈ Icc 0 (π/2) := ⟨by norm_num,by linarith [pi_gt_d2]⟩
  obtain ⟨θ,r,p,n,_,e⟩ := quarter_guarantee ht d (by norm_num)
  exact ⟨θ,r,p,n,by simpa only [show (153:ℝ)/100/3 = 51/100 by norm_num] using e _ (right_mem_Icc.mpr ht.1)⟩

end OrbitLoss
