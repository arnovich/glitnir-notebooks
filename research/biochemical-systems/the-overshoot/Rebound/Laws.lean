import Rebound.Binding

/-! Two production laws from the literature on antithetic integral feedback.

`gain k`: production `k z₁`. `saturating α κ`: production `α κ / (κ + z₂)`, which can never
exceed `α`. -/

namespace Rebound
open Set Filter Topology
open scoped NNReal

/-- Production in proportion to the first species. -/
def gain (k u _v : ℝ) : ℝ := k * u

/-- Production repressed by the second species, with maximum `α`. -/
noncomputable def saturating (α κ _u v : ℝ) : ℝ := α * κ / (κ + v)

variable {r : Rates} {s : Sites} {a b k α κ : ℝ} {x y c z₁ z₂ : ℝ → ℝ}

theorem gain_law (hk : 0 < k) : Law (gain k) where
  mono _ _ _ _ _ h _ _ := mul_le_mul_of_nonneg_left h hk.le
  strict _ _ _ _ _ h _ _ := mul_lt_mul_of_pos_left h hk

theorem saturating_law (hα : 0 < α) (hκ : 0 < κ) : Law (saturating α κ) where
  mono _ _ v v' _ _ h0 h := by unfold saturating; gcongr
  strict _ _ v v' _ _ h0 h := by unfold saturating; gcongr

theorem gain_regular (hk : 0 < k) : Regular (gain k) where
  nonneg u v hu _ := mul_nonneg hk.le hu
  growth := ⟨k, hk.le, fun u v hu hv => by unfold gain; nlinarith [mul_nonneg hk.le hv]⟩
  lipschitz := by
    have h : LocallyLipschitz fun p : ℝ × ℝ => max p.1 0 :=
      (LipschitzWith.prod_fst.locallyLipschitz).max_const 0
    exact (ContDiff.locallyLipschitz (𝕂 := ℝ) (f := fun u : ℝ => k * u) (by fun_prop)).comp h

/-- The saturating law with its denominator kept above `m` is locally Lipschitz everywhere. -/
theorem floored (α κ : ℝ) {m : ℝ} (hm : 0 < m) :
    LocallyLipschitz fun p : ℝ × ℝ => α * κ / max (κ + p.2) m := by
  have inv : LocallyLipschitzOn (Ioi 0) fun w : ℝ => α * κ / w :=
    fun w hw => (ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) (f := fun w : ℝ => α * κ / w)
      (contDiffAt_const.div contDiffAt_id (ne_of_gt hw))).imp fun K ⟨t, ht, h⟩ =>
        ⟨t, nhdsWithin_le_nhds ht, h⟩
  intro p
  have den : LocallyLipschitz fun p : ℝ × ℝ => max (κ + p.2) m :=
    (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)).max_const m
  have pos (p : ℝ × ℝ) : max (κ + p.2) m ∈ Ioi (0 : ℝ) := hm.trans_le (le_max_right _ _)
  obtain ⟨K, t, ht, h⟩ := inv (pos p)
  obtain ⟨K', t', ht', h'⟩ := den p
  refine ⟨K * K', t' ∩ (fun p : ℝ × ℝ => max (κ + p.2) m) ⁻¹' t, inter_mem ht' ?_,
    h.comp (h'.mono inter_subset_left) fun q hq => hq.2⟩
  exact (tendsto_nhdsWithin_iff.mpr ⟨den.continuous.continuousAt,
    Eventually.of_forall pos⟩) ht

theorem saturating_regular (hα : 0 < α) (hκ : 0 < κ) : Regular (saturating α κ) where
  nonneg u v _ hv := by unfold saturating; positivity
  growth := ⟨α, hα.le, fun u v hu hv => by
    unfold saturating
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hα.le hu, mul_nonneg hα.le hv, mul_nonneg hκ.le hu,
      mul_nonneg hu hv, mul_nonneg hv hv, mul_nonneg hα.le (mul_nonneg hu hv),
      mul_nonneg hα.le (mul_nonneg hv hv), mul_nonneg (mul_nonneg hα.le hκ.le) hu,
      mul_nonneg (mul_nonneg hα.le hκ.le) hv]⟩
  lipschitz := by
    have e : (fun p : ℝ × ℝ => saturating α κ (max p.1 0) (max p.2 0)) =
        fun p => α * κ / max (κ + p.2) κ := by
      funext p
      rw [saturating, ← max_add_add_left, add_zero]
    rw [e]
    exact floored α κ hκ

/-- A constant supply is also a regular law. -/
theorem constant_regular {f : ℝ} (hf : 0 ≤ f) : Regular fun _ _ => f where
  nonneg _ _ _ _ := hf
  growth := ⟨f, hf, fun u v hu hv => by nlinarith [mul_nonneg hf hu, mul_nonneg hf hv]⟩
  lipschitz := LocallyLipschitz.const f

theorem gain_unique {x' y' c' z₁' z₂' : ℝ → ℝ} (h : Loaded r (gain k) s a b x y c z₁ z₂)
    (h' : Loaded r (gain k) s a b x' y' c' z₁' z₂') : ∀ t ≥ 0,
    x t = x' t ∧ y t = y' t ∧ c t = c' t ∧ z₁ t = z₁' t ∧ z₂ t = z₂' t := fun t ht =>
  loaded_unique (G := gain k) (ContDiff.locallyLipschitz (𝕂 := ℝ) (by unfold gain; fun_prop))
    h h' (T := t) (fun _ _ => rfl) (fun _ _ => rfl) t ⟨ht, le_rfl⟩

theorem constant_unique {f : ℝ} {x' y' c' z₁' z₂' : ℝ → ℝ}
    (h : Loaded r (fun _ _ => f) s a b x y c z₁ z₂)
    (h' : Loaded r (fun _ _ => f) s a b x' y' c' z₁' z₂') : ∀ t ≥ 0,
    x t = x' t ∧ y t = y' t ∧ c t = c' t ∧ z₁ t = z₁' t ∧ z₂ t = z₂' t := fun t ht =>
  loaded_unique (G := fun _ _ => f) (LocallyLipschitz.const f)
    h h' (T := t) (fun _ _ => rfl) (fun _ _ => rfl) t ⟨ht, le_rfl⟩

/-- For the saturating law, uniqueness holds among all motions whose denominator never
vanishes. No sign is assumed. -/
theorem saturating_unique (hκ : 0 < κ) (hb : 0 < b) {x' y' c' z₁' z₂' : ℝ → ℝ}
    (h : Loaded r (saturating α κ) s a b x y c z₁ z₂)
    (h' : Loaded r (saturating α κ) s a b x' y' c' z₁' z₂')
    (d : ∀ t ≥ 0, κ + z₂ t ≠ 0) (d' : ∀ t ≥ 0, κ + z₂' t ≠ 0) : ∀ t ≥ 0,
    x t = x' t ∧ y t = y' t ∧ c t = c' t ∧ z₁ t = z₁' t ∧ z₂ t = z₂' t := by
  intro T hT
  have below {x y c z₁ z₂ : ℝ → ℝ} (h : Loaded r (saturating α κ) s a b x y c z₁ z₂)
      (d : ∀ t ≥ 0, κ + z₂ t ≠ 0) : ∃ m > 0, ∀ t ∈ Icc 0 T, m ≤ κ + z₂ t := by
    have cont : ContinuousOn (fun t => κ + z₂ t) (Icc 0 T) :=
      continuousOn_const.add (h.loop.dz₂.continuousOn.mono Icc_subset_Ici_self)
    obtain ⟨t₁, ht₁, low⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT⟩ cont
    refine ⟨κ + z₂ t₁, ?_, fun t ht => low ht⟩
    by_contra neg
    push Not at neg
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' ht₁.1 (cont.mono (Icc_subset_Icc_right ht₁.2))
      ⟨neg, by simp only [h.z₂0]; linarith⟩
    exact d t ht.1 e
  obtain ⟨m, hm, low⟩ := below h d
  obtain ⟨m', hm', low'⟩ := below h' d'
  refine loaded_unique (G := fun _ v => α * κ / max (κ + v) (min m m'))
    (floored α κ (lt_min hm hm')) h h' (T := T) (fun t ht => ?_) (fun t ht => ?_) T ⟨hT, le_rfl⟩
  · simp only [saturating, max_eq_left ((min_le_left _ _).trans (low t ht))]
  · simp only [saturating, max_eq_left ((min_le_right _ _).trans (low' t ht))]

/-- Every choice of rates has exactly this rest for the plain law. -/
theorem gain_rest (r : Rates) (hk : 0 < k) :
    Rest r (gain k) (r.γ * (r.δ * r.target) / k) (r.μ * k / (r.η * (r.γ * (r.δ * r.target)))) := by
  have := r.γ_pos; have := r.δ_pos; have := r.μ_pos; have := r.η_pos; have := r.target_pos
  exact ⟨by positivity, by positivity, by field_simp, by unfold gain; field_simp⟩

/-- The saturating law has a rest whenever its maximum exceeds what the target needs. -/
theorem saturating_rest (r : Rates) (hκ : 0 < κ) (hα : r.γ * (r.δ * r.target) < α) :
    ∃ a b, Rest r (saturating α κ) a b := by
  have := r.γ_pos; have := r.δ_pos; have := r.μ_pos; have := r.η_pos; have := r.target_pos
  set n := r.γ * (r.δ * r.target) with hn
  have npos : 0 < n := by positivity
  have gap : 0 < α - n := sub_pos.mpr hα
  have αpos := npos.trans hα
  refine ⟨r.μ * n / (r.η * (κ * (α - n))), κ * (α - n) / n, by positivity, by positivity, ?_, ?_⟩
  · field_simp
  · rw [saturating, ← hn]
    have : κ + κ * (α - n) / n = κ * α / n := by field_simp; ring
    rw [this]; field_simp

end Rebound
