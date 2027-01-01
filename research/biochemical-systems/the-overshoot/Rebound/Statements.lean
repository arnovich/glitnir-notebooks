import Rebound.Laws

/-! The statements used in the notebook, for the two feedback laws and for a constant supply. -/

open Set Filter MeasureTheory

namespace Rebound

variable {r : Rates} {s : Sites} {a b k α κ : ℝ} {x y c z₁ z₂ : ℝ → ℝ}

/-- The plain law `F = k z₁`: the motion exists for every choice of rates. -/
theorem plain_exists (r : Rates) (s : Sites) (hk : 0 < k) :
    ∃ a b x y c z₁ z₂, Rest r (gain k) a b ∧ Loaded r (gain k) s a b x y c z₁ z₂ ∧
      Physical s x y c z₁ z₂ := by
  obtain ⟨x, y, c, z₁, z₂, l, p⟩ := loaded_exists (gain_regular hk) (gain_rest r hk) s
  exact ⟨_, _, x, y, c, z₁, z₂, gain_rest r hk, l, p⟩

theorem plain_physical (hk : 0 < k) (rest : Rest r (gain k) a b)
    (h : Loaded r (gain k) s a b x y c z₁ z₂) : Physical s x y c z₁ z₂ := by
  obtain ⟨x', y', c', z₁', z₂', h', p⟩ := loaded_exists (gain_regular hk) rest s
  have e := gain_unique h h'
  exact ⟨fun t ht => (e t ht).1 ▸ p.posx t ht, fun t ht => (e t ht).2.1 ▸ p.posy t ht,
    fun t ht => (e t ht).2.2.1 ▸ p.posc t ht, fun t ht => (e t ht).2.2.1 ▸ p.cap t ht,
    fun t ht => (e t ht).2.2.2.1 ▸ p.posz₁ t ht, fun t ht => (e t ht).2.2.2.2 ▸ p.posz₂ t ht⟩

/-- **The plain law always overshoots.** Output falls below target and at some time rises
above it. No choice of the seven rates, the gain or the number of sites avoids this. -/
theorem plain_overshoots (hk : 0 < k) (rest : Rest r (gain k) a b)
    (h : Loaded r (gain k) s a b x y c z₁ z₂) :
    (∃ t ≥ 0, y t < r.target) ∧ ∃ t ≥ 0, r.target < y t :=
  ⟨h.dips, h.overshoots (gain_law hk) rest (plain_physical hk rest h)⟩

/-- **The excess catches up with the shortage.** At arbitrarily late times the area above
target is at least the area below it, less any `ε`. No settling is assumed. -/
theorem excess_catches_up (hk : 0 < k) (rest : Rest r (gain k) a b)
    (h : Loaded r (gain k) s a b x y c z₁ z₂) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t ≥ T, (∫ u in (0 : ℝ)..t, max (r.target - y u) 0) - ε ≤
      ∫ u in (0 : ℝ)..t, max (y u - r.target) 0 := by
  have mono : StrictMono fun u => k * u := fun _ _ h => mul_lt_mul_of_pos_left h hk
  have rest' : Rest r (fun u _ => k * u) (z₁ 0) (z₂ 0) := by rw [h.z₁0, h.z₂0]; exact rest
  obtain ⟨t, ht, low⟩ := h.loop.repaid mono rest' (plain_physical hk rest h).cap hε (max T 0)
  have t0 : 0 ≤ t := (le_max_right _ _).trans ht
  have cont : ContinuousOn y (Icc 0 t) := h.loop.dy.continuousOn.mono Icc_subset_Ici_self
  have i1 : IntervalIntegrable (fun u => max (y u - r.target) 0) volume 0 t :=
    ((cont.sub continuousOn_const).sup continuousOn_const).intervalIntegrable_of_Icc t0
  have i2 : IntervalIntegrable (fun u => max (r.target - y u) 0) volume 0 t :=
    ((continuousOn_const.sub cont).sup continuousOn_const).intervalIntegrable_of_Icc t0
  have e : area r y t = (∫ u in (0 : ℝ)..t, max (y u - r.target) 0) -
      ∫ u in (0 : ℝ)..t, max (r.target - y u) 0 := by
    rw [area, ← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rcases le_total (y u) r.target with q | q
    · simp only [max_eq_right (sub_nonpos.mpr q), max_eq_left (sub_nonneg.mpr q)]; ring
    · simp only [max_eq_left (sub_nonneg.mpr q), max_eq_right (sub_nonpos.mpr q)]; ring
  exact ⟨t, (le_max_left _ _).trans ht, by linarith⟩

/-- **A bounded supply overshoots too.** The law `F = α κ / (κ + z₂)` never makes more than
`α`. Whenever `α` is enough to hold the target, a motion exists, and every motion that keeps
`κ + z₂` nonzero falls below target and later or earlier rises above it. -/
theorem saturating_overshoots (r : Rates) (s : Sites) (hκ : 0 < κ)
    (hα : r.γ * (r.δ * r.target) < α) :
    ∃ a b, Rest r (saturating α κ) a b ∧
      (∃ x y c z₁ z₂, Loaded r (saturating α κ) s a b x y c z₁ z₂ ∧ ∀ t ≥ 0, κ + z₂ t ≠ 0) ∧
      ∀ x y c z₁ z₂, Loaded r (saturating α κ) s a b x y c z₁ z₂ → (∀ t ≥ 0, κ + z₂ t ≠ 0) →
        (∃ t ≥ 0, y t < r.target) ∧ ∃ t ≥ 0, r.target < y t := by
  have αpos : 0 < α := (mul_pos r.γ_pos (mul_pos r.δ_pos r.target_pos)).trans hα
  obtain ⟨a, b, rest⟩ := saturating_rest r hκ hα
  obtain ⟨x, y, c, z₁, z₂, l, p⟩ := loaded_exists (saturating_regular αpos hκ) rest s
  have ok : ∀ t ≥ 0, κ + z₂ t ≠ 0 := fun t ht =>
    ne_of_gt (add_pos_of_pos_of_nonneg hκ (p.posz₂ t ht))
  refine ⟨a, b, rest, ⟨x, y, c, z₁, z₂, l, ok⟩, fun x' y' c' z₁' z₂' l' ok' => ⟨l'.dips, ?_⟩⟩
  obtain ⟨t, ht, high⟩ := l.overshoots (saturating_law αpos hκ) rest p
  exact ⟨t, ht, (saturating_unique hκ rest.pos₂ l l' ok ok' t ht).2.1 ▸ high⟩

/-- **Without feedback there is no overshoot.** Hold production at its resting value. The
same load never lifts output above target, and the lost area is at most the amount held by
the sites at target, divided by `δ`. -/
theorem constant_supply (rest : Rest r (fun _ _ => r.γ * (r.δ * r.target)) a b)
    (h : Loaded r (fun _ _ => r.γ * (r.δ * r.target)) s a b x y c z₁ z₂) : ∀ t ≥ 0,
      y t ≤ r.target ∧ ∫ u in (0 : ℝ)..t, (r.target - y u) ≤ s.held r / r.δ := by
  have f0 : 0 ≤ r.γ * (r.δ * r.target) :=
    (mul_pos r.γ_pos (mul_pos r.δ_pos r.target_pos)).le
  obtain ⟨x', y', c', z₁', z₂', h', p⟩ := loaded_exists (constant_regular f0) rest s
  have e := constant_unique h h'
  have phys : Physical s x y c z₁ z₂ :=
    ⟨fun t ht => (e t ht).1 ▸ p.posx t ht, fun t ht => (e t ht).2.1 ▸ p.posy t ht,
      fun t ht => (e t ht).2.2.1 ▸ p.posc t ht, fun t ht => (e t ht).2.2.1 ▸ p.cap t ht,
      fun t ht => (e t ht).2.2.2.1 ▸ p.posz₁ t ht, fun t ht => (e t ht).2.2.2.2 ▸ p.posz₂ t ht⟩
  intro t ht
  obtain ⟨hy, -, low⟩ := h.steady_supply phys t ht
  refine ⟨hy, ?_⟩
  have : ∫ u in (0 : ℝ)..t, (r.target - y u) = -area r y t := by
    rw [area, ← intervalIntegral.integral_neg]; simp
  linarith

end Rebound
