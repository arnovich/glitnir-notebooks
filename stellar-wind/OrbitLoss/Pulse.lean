import OrbitLoss.Model

/-!
# Response to a single pulse

A constant rate on [a,b] is a difference of two ramps. The kink at the
start of each ramp causes no loss of differentiability in the radial state.
All response formulas below hold in any nondecreasing clock.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {T K a b : ℝ} {θ v : ℝ → ℝ}

/-- Composing with the positive part is harmless where the derivative vanishes. -/
lemma positive_part {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t) (h₀ : g' 0 = 0)
    (u : ℝ) : HasDerivAt (fun t => g (max t 0)) (g' (max u 0)) u := by
  rcases lt_trichotomy u 0 with h|rfl|h
  · rw [max_eq_right h.le, h₀]
    apply (hasDerivAt_const u (g 0)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    rw [max_eq_right (le_of_lt ht)]
  · rw [max_self, h₀, ← hasDerivWithinAt_univ, ← Ici_union_Iic (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · have h := hd 0
      rw [h₀] at h
      exact h.hasDerivWithinAt.congr (fun t ht => by rw [max_eq_left ht]) (by simp)
    · exact (hasDerivWithinAt_const 0 (Iic 0) (g 0)).congr
        (fun t ht => by rw [max_eq_right ht]) (by simp)
  · rw [max_eq_left h.le]
    apply (hd u).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    rw [max_eq_left (le_of_lt ht)]

def dropY (u : ℝ) := sin (max u 0) - max u 0
def riseP (u : ℝ) := 1 - cos (max u 0)

lemma dropY_deriv (u : ℝ) : HasDerivAt dropY (-riseP u) u := by
  have hd (t : ℝ) : HasDerivAt (fun s => sin s - s) (cos t - 1) t :=
    (hasDerivAt_sin t).sub (hasDerivAt_id' t)
  rw [show -riseP u = cos (max u 0) - 1 by unfold riseP; ring]
  exact positive_part (g' := fun t => cos t - 1) hd (by simp) u

lemma riseP_deriv (u : ℝ) : HasDerivAt riseP (dropY u + max u 0) u := by
  have hd (t : ℝ) : HasDerivAt (fun s => 1 - cos s) (sin t) t := by
    simpa using (hasDerivAt_cos t).const_sub 1
  rw [show dropY u + max u 0 = sin (max u 0) by unfold dropY; ring]
  exact positive_part hd sin_zero u

lemma Sweep.ramp (h : Sweep T θ v) (ha : 0 ≤ a) :
    Motion T v (fun t => max (θ t - a) 0) (fun t => dropY (θ t - a))
      (fun t => riseP (θ t - a)) := by
  have hc : ContinuousOn (fun t => θ t - a) (Icc 0 T) := h.cont.sub continuousOn_const
  have cy : Continuous dropY := continuous_iff_continuousAt.mpr fun t => (dropY_deriv t).continuousAt
  have cp : Continuous riseP := continuous_iff_continuousAt.mpr fun t => (riseP_deriv t).continuousAt
  refine ⟨cy.comp_continuousOn hc, cp.comp_continuousOn hc,
    by simp [dropY, h.start, max_eq_right (neg_nonpos.mpr ha)],
    by simp [riseP, h.start, max_eq_right (neg_nonpos.mpr ha)], ?_, ?_⟩
  · intro t ht
    convert (dropY_deriv (θ t - a)).comp t ((h.speed t ht).sub_const a) using 1
    · rfl
    ring
  · intro t ht
    convert (riseP_deriv (θ t - a)).comp t ((h.speed t ht).sub_const a) using 1
    · rfl
    ring

/-- Cumulative mass lost in one pulse. -/
def packet (K a b u : ℝ) := K * max (u - a) 0 + (-K) * max (u - b) 0

def packetY (K a b u : ℝ) := K * dropY (u - a) + (-K) * dropY (u - b)
def packetP (K a b u : ℝ) := K * riseP (u - a) + (-K) * riseP (u - b)

lemma Sweep.packet_motion (h : Sweep T θ v) (K : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Motion T v (packet K a b ∘ θ) (packetY K a b ∘ θ) (packetP K a b ∘ θ) :=
  (h.ramp ha).linear (h.ramp (ha.trans hab)) K (-K)

lemma packet_finished {u : ℝ} (hab : a ≤ b) (hb : b ≤ u) :
    packet K a b u = K * (b - a) ∧
    packetY K a b u + K * (b - a) = K * (sin (u - a) - sin (u - b)) ∧
    packetP K a b u = K * (cos (u - b) - cos (u - a)) := by
  simp only [packet, packetY, packetP, dropY, riseP, max_eq_left (sub_nonneg.mpr hb),
    max_eq_left (sub_nonneg.mpr (hab.trans hb))]
  constructor
  · ring
  constructor <;> ring

lemma packet_change {u z : ℝ} (hK : 0 ≤ K) (hab : a ≤ b) (h : u ≤ z) :
    0 ≤ packet K a b z - packet K a b u ∧
    packet K a b z - packet K a b u ≤ K * (z - u) := by
  have hk : ∀ r s : ℝ, r ≤ s → K*r ≤ K*s := fun _ _ hle => mul_le_mul_of_nonneg_left hle hK
  rw [show packet K a b z - packet K a b u =
    K * (max (z-a) 0 - max (z-b) 0 - (max (u-a) 0 - max (u-b) 0)) by unfold packet; ring]
  have hc : 0 ≤ max (z-a) 0 - max (z-b) 0 - (max (u-a) 0 - max (u-b) 0) ∧
      max (z-a) 0 - max (z-b) 0 - (max (u-a) 0 - max (u-b) 0) ≤ z-u := by
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  exact ⟨mul_nonneg hK hc.1, hk _ _ hc.2⟩

lemma Sweep.packet_cap (h : Sweep T θ v) (hK : 0 ≤ K) (ha : 0 ≤ a) (hab : a ≤ b) :
    Capped T K θ (packet K a b ∘ θ) := by
  refine ⟨?_, ?_⟩
  · simp [packet, h.start, max_eq_right (neg_nonpos.mpr ha),
      max_eq_right (neg_nonpos.mpr (ha.trans hab))]
  · intro s t hs hst ht
    exact packet_change hK hab (h.monotone ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst)

end OrbitLoss
