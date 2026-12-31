import OrbitLoss.Clock

/-!
# A physical-time statement

The normalized two-body dynamics with unit specific angular momentum are
written in polar coordinates. The admissibility condition still caps loss
per radian. Elapsed time can vary between histories.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {W T Q E K : ℝ} {θ r q y p : ℝ → ℝ}

/-- The radius r stays positive. The radial speed p is zero initially;
conservation of specific angular momentum gives tangential speed 1/r. -/
structure Newton (T : ℝ) (θ q r p : ℝ → ℝ) : Prop where
  turn : Sweep T θ (fun t => (r t)⁻¹ ^ 2)
  cr : ContinuousOn r (Icc 0 T)
  cp : ContinuousOn p (Icc 0 T)
  positive : ∀ t ∈ Icc 0 T, 0 < r t
  r0 : r 0 = 1
  p0 : p 0 = 0
  dr : ∀ t ∈ Ioo 0 T, HasDerivAt r (p t) t
  dp : ∀ t ∈ Ioo 0 T, HasDerivAt p (1 / (r t)^3 - (1 - q t) / (r t)^2) t

/-- Twice total specific energy in physical coordinates. -/
def energy₂ (Q R P : ℝ) := P^2 + 1 / R^2 - 2 * (1 - Q) / R

lemma energy_coordinates (Q R P : ℝ) :
    energy₂ Q R P = twiceEnergy Q (R⁻¹ - 1) P := by
  simp only [energy₂,twiceEnergy,div_eq_mul_inv]
  ring

lemma Newton.motion (n : Newton T θ q r p) :
    Motion T (fun t => (r t)⁻¹ ^ 2) q (fun t => (r t)⁻¹ - 1) p := by
  refine ⟨(n.cr.inv₀ (fun s hs => (n.positive s hs).ne')).sub continuousOn_const, n.cp,
    by simp [n.r0],n.p0,?_,?_⟩
  · intro t ht
    have hr := n.positive t (Ioo_subset_Icc_self ht)
    convert ((n.dr t ht).inv hr.ne').sub_const 1 using 1
    field_simp
  · intro t ht
    have hr := n.positive t (Ioo_subset_Icc_self ht)
    convert n.dp t ht using 1
    field_simp
    ring

lemma Motion.newton (m : Motion T (fun t => (1 + y t)^2) q y p)
    (h : Sweep T θ (fun t => (1 + y t)^2)) (hy : ∀ t ∈ Icc 0 T, 0 < 1 + y t) :
    Newton T θ q (fun t => (1 + y t)⁻¹) p := by
  refine ⟨by simpa using h,
    (continuousOn_const.add m.cy).inv₀ (fun t ht => (hy t ht).ne'), m.cp,
    fun t ht => inv_pos.mpr (hy t ht), by simp [m.y0],m.p0,?_,?_⟩
  · intro t ht
    have hr := hy t (Ioo_subset_Icc_self ht)
    convert ((m.dy t ht).const_add 1).inv hr.ne' using 1
    field_simp
  · intro t ht
    convert m.dp t ht using 1
    simp only [div_eq_mul_inv,inv_pow,inv_inv]
    ring

/-- Physically reachable energy after a sweep W. The wind satisfies
an increment constraint measured in inertial polar angle. -/
def TimeReachable (W K Q E : ℝ) : Prop :=
  ∃ T θ q r p, 0 ≤ T ∧ Newton T θ q r p ∧ Capped T K θ q ∧ θ T = W ∧ q T = Q ∧
    energy₂ Q (r T) (p T) = 2 * E

lemma Reachable.real_time (hW : W ∈ Icc 0 π) (a : Reachable W K Q E) :
    TimeReachable W K Q E := by
  obtain ⟨q,y,p,d,hq,m,hy,he⟩ := a
  have hu (s : ℝ) (hs : s ∈ Icc 0 W) : y s ≤ 0 := by
    have hh := m.inverse_antitone (unit_sweep W) d hW.2 (left_mem_Icc.mpr hW.1) hs hs.1
    exact hh.trans m.y0.le
  obtain ⟨T,θ,c⟩ := clock_exists hW.1 m.cy hy hu
  obtain ⟨dc,mc⟩ := c.retime d m
  have n := mc.newton c.sweep (fun t ht => hy (θ t) (c.maps ht))
  refine ⟨T,θ,_,_,_,hW.1.trans c.duration,n,dc,c.finish,?_,?_⟩
  · simp [c.finish,hq]
  · rw [energy_coordinates]
    simpa [c.finish] using he

/-- Exact interval in physical time. No relaxed or limiting controls. -/
theorem time_energy_range (hW : W ∈ Icc 0 π) (hK : 0 < K)
    (hQ : Q ∈ Ico 0 1) (hc : Q ≤ K * W) :
    TimeReachable W K Q E ↔ 2 * E ∈ Icc ((floorAmp K W Q)^2 - (1-Q)^2)
      ((ceilingAmp K Q)^2 - (1-Q)^2) := by
  constructor
  · rintro ⟨T,θ,q,r,p,hT,n,d,hw,hq,he⟩
    rw [energy_coordinates] at he
    have hh := n.motion.energy_bounds n.turn d hT hK (hw.trans_le hW.2)
    rw [hw,hq,he] at hh
    exact hh
  · exact fun h => ((energy_range hW hK hQ hc).mpr h).real_time hW

end OrbitLoss
