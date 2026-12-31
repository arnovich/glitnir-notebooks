import MissingBit.Model

/-! # Comparison without differentiating a schedule

We work with increments on arbitrary subintervals. If a quantity increases
at rate at least δ whenever it is below L, integrate from its last visit
to L, or from the initial time if it has stayed below L.
-/

namespace MissingBit
open Set MeasureTheory

/-- Scalar integral balance with rate r. -/
structure Balance (f r : ℝ → ℝ) : Prop where
  cont : ContinuousOn f horizon
  integrable : IntervalIntegrable r volume 0 25
  change : ∀ a ∈ horizon, ∀ b ∈ horizon, f b - f a = ∫ s in a..b, r s

theorem within_horizon {a b : ℝ} (ha : a ∈ horizon) (hb : b ∈ horizon) :
    uIcc a b ⊆ uIcc (0 : ℝ) 25 := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 25)]
  exact uIcc_subset_Icc ha hb

theorem start_mem : (0 : ℝ) ∈ horizon := by norm_num [horizon]

variable {x : ℝ → State} {x₀ : State} {F : ℝ → State → State}

theorem IntegralSolution.start (h : IntegralSolution F x₀ x) : x 0 = x₀ := by
  simpa using h.eqn 0 start_mem

theorem IntegralSolution.coord (h : IntegralSolution F x₀ x) (i : Fin 4) :
    Balance (fun t => x t i) (fun t => F t (x t) i) := by
  let L : State →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine ⟨L.continuous.comp_continuousOn h.cont,
    ⟨L.integrable_comp h.integrable.1, L.integrable_comp h.integrable.2⟩, ?_⟩
  intro a ha b hb
  have ha' := h.integrable.mono_set (within_horizon start_mem ha)
  have hab := h.integrable.mono_set (within_horizon ha hb)
  change L (x b) - L (x a) = ∫ t in a..b, L (F t (x t))
  rw [L.intervalIntegral_comp_comm hab, h.eqn a ha, h.eqn b hb,
    ← intervalIntegral.integral_add_adjacent_intervals ha' hab, ← map_sub]
  congr 1
  abel

namespace Balance
variable {f g r q : ℝ → ℝ}

theorem add (h : Balance f r) (k : Balance g q) :
    Balance (fun t => f t + g t) (fun t => r t + q t) := by
  refine ⟨h.cont.add k.cont, h.integrable.add k.integrable, ?_⟩
  intro a ha b hb
  rw [intervalIntegral.integral_add (h.integrable.mono_set (within_horizon ha hb))
      (k.integrable.mono_set (within_horizon ha hb)), ← h.change a ha b hb, ← k.change a ha b hb]
  ring

theorem mul (h : Balance f r) (c : ℝ) :
    Balance (fun t => c * f t) (fun t => c * r t) := by
  refine ⟨continuousOn_const.mul h.cont, h.integrable.const_mul c, ?_⟩
  intro a ha b hb
  rw [intervalIntegral.integral_const_mul, ← h.change a ha b hb]
  ring

/-- A rate bound only on the open interval suffices. -/
theorem gain (h : Balance f r) {a b δ : ℝ} (ha : a ∈ horizon) (hb : b ∈ horizon)
    (hab : a ≤ b) (rate : ∀ t ∈ Ioo a b, δ ≤ r t) :
    δ * (b - a) ≤ f b - f a := by
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ => δ) volume a b)
    (h.integrable.mono_set (within_horizon ha hb)) rate
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [h.change a ha b hb, mul_comm]
  exact hi

variable {L δ A s : ℝ}

/-- The ramp stops when it reaches the threshold. -/
theorem lower (h : Balance f r) (rate : ∀ t ∈ horizon, f t < L → δ ≤ r t)
    (hδ : 0 ≤ δ) (base : A ≤ f s) (hs : s ∈ horizon) :
    ∀ t ∈ Icc s 25, min L (A + δ * (t - s)) ≤ f t := by
  intro t ht
  have sub : Icc s t ⊆ horizon := Icc_subset_Icc hs.1 ht.2
  have ht' : t ∈ horizon := sub ⟨ht.1, le_rfl⟩
  by_cases visits : (Icc s t ∩ f ⁻¹' Ici L).Nonempty
  · have compact := (h.cont.mono sub).upperSemicontinuousOn.isCompact_inter_preimage_Ici
      isCompact_Icc L
    obtain ⟨a, ha, last⟩ := compact.exists_isGreatest visits
    have slope : δ * (t - a) ≤ f t - f a := by
      apply h.gain (sub ha.1) ht' ha.1.2
      intro b hb
      have hb' : b ∈ Icc s t := ⟨ha.1.1.trans hb.1.le, hb.2.le⟩
      exact rate b (sub hb') (lt_of_not_ge fun hge => (not_le_of_gt hb.1) (last ⟨hb', hge⟩))
    apply (min_le_left _ _).trans
    have : L ≤ f a := ha.2
    linarith [mul_nonneg hδ (sub_nonneg.mpr ha.1.2)]
  · have slope : δ * (t - s) ≤ f t - f s := by
      apply h.gain hs ht' ht.1
      intro b hb
      exact rate b (sub (Ioo_subset_Icc_self hb))
        (lt_of_not_ge fun hge => visits ⟨b, Ioo_subset_Icc_self hb, hge⟩)
    exact (min_le_right _ _).trans (by linarith)

/-- Reversing the sign gives the descending ramp. -/
theorem upper (h : Balance f r) (rate : ∀ t ∈ horizon, L < f t → r t ≤ -δ)
    (hδ : 0 ≤ δ) (base : f s ≤ A) (hs : s ∈ horizon) :
    ∀ t ∈ Icc s 25, f t ≤ max L (A - δ * (t - s)) := by
  intro t ht
  have hr : ∀ b ∈ horizon, -1 * f b < -L → δ ≤ -1 * r b := by
    intro b hb hlt
    linarith [rate b hb (by linarith)]
  have k := (h.mul (-1)).lower hr hδ (A := -A) (by linarith) hs t ht
  rcases min_choice (-L) (-A + δ * (t - s)) with hc | hc <;> rw [hc] at k
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem nonneg (h : Balance f r) (rate : ∀ t ∈ horizon, f t < 0 → 0 ≤ r t)
    (base : 0 ≤ f 0) : ∀ t ∈ horizon, 0 ≤ f t := by
  simpa using h.lower rate le_rfl base start_mem

theorem le_const (h : Balance f r) (rate : ∀ t ∈ horizon, L < f t → r t ≤ 0)
    (base : f 0 ≤ L) : ∀ t ∈ horizon, f t ≤ L := by
  simpa using h.upper (δ := 0) (L := L) (by simpa using rate) le_rfl base start_mem

end Balance
end MissingBit
