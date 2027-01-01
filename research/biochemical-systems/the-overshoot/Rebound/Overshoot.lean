import Rebound.Barrier

/-! Every shortage in an exactly adapting feedback loop is repaid.

A precursor `x` makes an output `y`. Two controller species annihilate each other: one is
made at a constant rate `μ`, the other in proportion to `y`. Their difference stores the
running error, so `y` can rest only at `μ / θ`. Something removes output at a rate `w`,
which may depend on anything, as long as the total ever removed stays bounded. -/

namespace Rebound
open Set Filter Topology MeasureTheory

/-- Rates of the loop: loss of `x` and `y`, reference, sensing, annihilation. -/
structure Rates where
  γ : ℝ
  δ : ℝ
  μ : ℝ
  θ : ℝ
  η : ℝ
  γ_pos : 0 < γ
  δ_pos : 0 < δ
  μ_pos : 0 < μ
  θ_pos : 0 < θ
  η_pos : 0 < η

/-- The only output level at which the loop can rest. -/
noncomputable def Rates.target (r : Rates) : ℝ := r.μ / r.θ

/-- One motion for `t ≥ 0`. Production of `x` is any function `F` of the two controller
species, and `c` is the net amount of output removed so far, up to a constant. -/
structure Loop (r : Rates) (F : ℝ → ℝ → ℝ) (x y c w z₁ z₂ : ℝ → ℝ) : Prop where
  dx : Moves x fun t => F (z₁ t) (z₂ t) - r.γ * x t
  dy : Moves y fun t => x t - r.δ * y t - w t
  dc : Moves c w
  dz₁ : Moves z₁ fun t => r.μ - r.η * z₁ t * z₂ t
  dz₂ : Moves z₂ fun t => r.θ * y t - r.η * z₁ t * z₂ t

/-- A resting level `(a, b)` of the controller: annihilation matches the reference and
production holds the output at its target. -/
structure Rest (r : Rates) (F : ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  pos₁ : 0 < a
  pos₂ : 0 < b
  balance : r.η * a * b = r.μ
  supply : F a b = r.γ * (r.δ * r.target)

variable {r : Rates} {F : ℝ → ℝ → ℝ} {x y c w z₁ z₂ : ℝ → ℝ} {a b : ℝ}

theorem Rates.sense (r : Rates) : r.θ * r.target = r.μ := by
  have := r.θ_pos.ne'
  unfold Rates.target; field_simp

/-- The stored error moves exactly with the output error. -/
theorem Loop.stored (h : Loop r F x y c w z₁ z₂) :
    Moves (fun t => z₂ t - z₁ t) fun t => r.θ * (y t - r.target) := fun t ht =>
  ((h.dz₂ t ht).sub (h.dz₁ t ht)).congr_deriv (by linear_combination r.sense)

theorem Loop.nonneg₁ (h : Loop r F x y c w z₁ z₂) (h0 : 0 ≤ z₁ 0) : ∀ t ≥ 0, 0 ≤ z₁ t :=
  h.dz₁.stays_above le_rfl h0 fun t _ e => by simpa [e] using r.μ_pos

/-- If a species `z` is made at least at rate `μ` and its partner stays below
`z + (b - a) - ε`, then `z` ends up strictly above its resting level `a`. -/
theorem ends_above {z p : ℝ → ℝ} {ε T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (bal : r.η * a * b = r.μ) (hε : 0 < ε) (hT : 0 ≤ T) (z0 : ∀ t ≥ T, 0 ≤ z t)
    {z' : ℝ → ℝ} (hz : Moves z z') (rate : ∀ t ≥ T, r.μ - r.η * z t * p t ≤ z' t)
    (hp : ∀ t ≥ T, p t ≤ z t + (b - a) - ε) : ∃ Z > a, ∃ U ≥ T, ∀ t ≥ U, Z ≤ z t := by
  have hη := r.η_pos
  set h := ε * a / (a + b + ε) with hh
  have hpos : 0 < h := by positivity
  have hmul : h * (a + b + ε) = ε * a := by rw [hh]; field_simp
  have hlt : h < ε := by nlinarith
  -- Annihilation at the higher level stays short of the reference.
  have margin : 0 < r.η * (h * (2 * ε - h)) := by
    have : 0 < 2 * ε - h := by linarith
    positivity
  refine ⟨a + h, by linarith, hz.eventually_above (s := min r.μ (r.η * (h * (2 * ε - h))))
    hT (lt_min r.μ_pos margin) fun t ht hle => le_trans ?_ (rate t ht)⟩
  have z0 := z0 t ht
  have step : r.η * z t * p t ≤ r.η * (z t * (z t + (b - a) - ε)) := by
    rw [mul_assoc]; gcongr; exact hp t ht
  rcases le_total (z t + (b - a) - ε) 0 with neg | pos
  · have : z t * (z t + (b - a) - ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos z0 neg
    exact (min_le_left _ _).trans (by nlinarith)
  · have : z t * (z t + (b - a) - ε) ≤ (a + h) * (a + h + (b - a) - ε) := by gcongr
    refine (min_le_right _ _).trans ?_
    have := mul_le_mul_of_nonneg_left this hη.le
    have e : r.η * ((a + h) * (a + h + (b - a) - ε)) = r.μ - r.η * (h * (2 * ε - h)) := by
      linear_combination bal + r.η * hmul
    linarith

/-- The mirror statement: a partner above `z + (b - a) + ε` drives `z` strictly below `a`. -/
theorem ends_below {z p : ℝ → ℝ} {ε T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (bal : r.η * a * b = r.μ) (hε : 0 < ε) (hT : 0 ≤ T)
    {z' : ℝ → ℝ} (hz : Moves z z') (rate : ∀ t ≥ T, z' t ≤ r.μ - r.η * z t * p t)
    (hp : ∀ t ≥ T, z t + (b - a) + ε ≤ p t) :
    ∃ Z, 0 < Z ∧ Z < a ∧ ∃ U ≥ T, ∀ t ≥ U, z t ≤ Z := by
  have hη := r.η_pos
  set h := ε * a / (a + b + ε) with hh
  have hpos : 0 < h := by positivity
  have hmul : h * (a + b + ε) = ε * a := by rw [hh]; field_simp
  have hlt : h < ε := by nlinarith
  have hla : h < a := by nlinarith
  refine ⟨a - h, by linarith, by linarith, hz.eventually_below (s := r.η * h ^ 2) hT
    (by positivity) fun t ht hle => (rate t ht).trans ?_⟩
  have zt : 0 < z t := by linarith
  have : (a - h) * (a - h + (b - a) + ε) ≤ z t * p t :=
    mul_le_mul hle (by linarith [hp t ht]) (by linarith) zt.le
  have := mul_le_mul_of_nonneg_left this hη.le
  have e : r.η * ((a - h) * (a - h + (b - a) + ε)) = r.μ + r.η * h ^ 2 := by
    linear_combination bal - r.η * hmul
  linarith

/-- Production held above its resting value ends with `x` above its resting value. -/
theorem Loop.supply_above (h : Loop r F x y c w z₁ z₂) {ρ T : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ)
    (hF : ∀ t ≥ T, r.γ * (r.δ * r.target) + ρ ≤ F (z₁ t) (z₂ t)) :
    ∃ σ > 0, ∃ U ≥ T, ∀ t ≥ U, r.δ * r.target + σ ≤ x t := by
  have hγ := r.γ_pos
  refine ⟨ρ / (2 * r.γ), by positivity, h.dx.eventually_above (s := ρ / 2) hT (by positivity)
    fun t ht hle => ?_⟩
  have := mul_le_mul_of_nonneg_left hle hγ.le
  have e : r.γ * (r.δ * r.target + ρ / (2 * r.γ)) = r.γ * (r.δ * r.target) + ρ / 2 := by
    field_simp
  linarith [hF t ht]

theorem Loop.supply_below (h : Loop r F x y c w z₁ z₂) {ρ T : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ)
    (hF : ∀ t ≥ T, F (z₁ t) (z₂ t) ≤ r.γ * (r.δ * r.target) - ρ) :
    ∃ σ > 0, ∃ U ≥ T, ∀ t ≥ U, x t ≤ r.δ * r.target - σ := by
  have hγ := r.γ_pos
  refine ⟨ρ / (2 * r.γ), by positivity, h.dx.eventually_below (s := ρ / 2) hT (by positivity)
    fun t ht hle => ?_⟩
  have := mul_le_mul_of_nonneg_left hle hγ.le
  have e : r.γ * (r.δ * r.target - ρ / (2 * r.γ)) = r.γ * (r.δ * r.target) - ρ / 2 := by
    field_simp
  linarith [hF t ht]

/-- Output plus the amount removed, with the stored error added so that only supply is left. -/
theorem Loop.total (h : Loop r F x y c w z₁ z₂) :
    Moves (fun t => y t + c t + r.δ / r.θ * (z₂ t - z₁ t)) fun t => x t - r.δ * r.target := by
  intro t ht
  have := r.θ_pos.ne'
  exact (((h.dy t ht).add (h.dc t ht)).add ((h.stored t ht).const_mul (r.δ / r.θ))).congr_deriv
    (by field_simp; ring)

/-- **No lasting shortage.** Whatever the start, the stored error cannot stay a fixed amount
below its resting value. Production may be any function of `z₁` alone that is increasing. -/
theorem Loop.not_below {f : ℝ → ℝ} (h : Loop r (fun u _ => f u) x y c w z₁ z₂)
    (hf : StrictMono f) (rest : Rest r (fun u _ => f u) a b) (start : 0 ≤ z₁ 0)
    {B : ℝ} (hc : ∀ t ≥ 0, c t ≤ B) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t ≥ T, b - a - ε ≤ z₂ t - z₁ t := by
  by_contra no
  push Not at no
  have hT : (0 : ℝ) ≤ max T 0 := le_max_right _ _
  have no' : ∀ t ≥ max T 0, z₂ t - z₁ t < b - a - ε := fun t ht => no t ((le_max_left _ _).trans ht)
  obtain ⟨Z, hZ, U, hU, above⟩ := ends_above (r := r) rest.pos₁ rest.pos₂ rest.balance hε hT
    (fun t ht => h.nonneg₁ start t (hT.trans ht)) h.dz₁ (fun _ _ => le_rfl)
    (fun t ht => by linarith [no' t ht])
  have hU0 := hT.trans hU
  obtain ⟨σ, hσ, V, hV, supply⟩ := h.supply_above (ρ := f Z - f a) hU0 (sub_pos.mpr (hf hZ))
    fun t ht => by
      have := rest.supply
      linarith [hf.monotone (above t ht)]
  have hV0 := hU0.trans hV
  -- The total grows for ever, and neither the removal nor the stored error can absorb it.
  have hr : 0 < r.δ / r.θ := div_pos r.δ_pos r.θ_pos
  obtain ⟨W, hW, big⟩ := h.total.passes hV0 hσ (fun t ht => by linarith [supply t ht])
    (r.target + 1 + B + r.δ / r.θ * (b - a - ε))
  obtain ⟨S, hS, up⟩ := h.stored.passes (hV0.trans hW) r.θ_pos (fun t ht => by
    have := big t ht
    have q := mul_le_mul_of_nonneg_left (no' t (hU.trans (hV.trans (hW.trans ht)))).le hr.le
    have := hc t (hV0.trans (hW.trans ht))
    nlinarith [r.θ_pos]) (b - a)
  linarith [up S le_rfl, no' S (hU.trans (hV.trans (hW.trans hS)))]

/-- **No lasting excess.** The mirror statement. -/
theorem Loop.not_above {f : ℝ → ℝ} (h : Loop r (fun u _ => f u) x y c w z₁ z₂)
    (hf : StrictMono f) (rest : Rest r (fun u _ => f u) a b)
    {B : ℝ} (hc : ∀ t ≥ 0, -B ≤ c t) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t ≥ T, z₂ t - z₁ t ≤ b - a + ε := by
  by_contra no
  push Not at no
  have hT : (0 : ℝ) ≤ max T 0 := le_max_right _ _
  have no' : ∀ t ≥ max T 0, b - a + ε < z₂ t - z₁ t := fun t ht => no t ((le_max_left _ _).trans ht)
  obtain ⟨Z, -, hZ, U, hU, below⟩ := ends_below (r := r) rest.pos₁ rest.pos₂ rest.balance hε hT
    h.dz₁ (fun _ _ => le_rfl) (fun t ht => by linarith [no' t ht])
  have hU0 := hT.trans hU
  obtain ⟨σ, hσ, V, hV, supply⟩ := h.supply_below (ρ := f a - f Z) hU0 (sub_pos.mpr (hf hZ))
    fun t ht => by
      have := rest.supply
      linarith [hf.monotone (below t ht)]
  have hV0 := hU0.trans hV
  have hr : 0 < r.δ / r.θ := div_pos r.δ_pos r.θ_pos
  obtain ⟨W, hW, big⟩ := h.total.neg.passes hV0 hσ (fun t ht => by linarith [supply t ht])
    (1 - r.target + B - r.δ / r.θ * (b - a + ε))
  obtain ⟨S, hS, up⟩ := h.stored.neg.passes (hV0.trans hW) r.θ_pos (fun t ht => by
    have := big t ht
    have q := mul_le_mul_of_nonneg_left (no' t (hU.trans (hV.trans (hW.trans ht)))).le hr.le
    have := hc t (hV0.trans (hW.trans ht))
    nlinarith [r.θ_pos]) (a - b)
  linarith [up S le_rfl, no' S (hU.trans (hV.trans (hW.trans hS)))]

/-- The running output error, as an area. -/
noncomputable def area (r : Rates) (y : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (y s - r.target)

theorem Loop.area_eq (h : Loop r F x y c w z₁ z₂) {t : ℝ} (ht : 0 ≤ t) :
    r.θ * area r y t = (z₂ t - z₁ t) - (z₂ 0 - z₁ 0) := by
  have sub : Icc 0 t ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  rw [area, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (h.stored.continuousOn.mono sub)
    (fun s hs => (h.stored s hs.1.le).mono fun u hu => hs.1.le.trans (le_of_lt hu)) ?_
  exact ((continuousOn_const.mul ((h.dy.continuousOn.mono sub).sub continuousOn_const))).intervalIntegrable_of_Icc ht

/-- **Every shortage is repaid.** From rest, the area above target catches up with the area
below it, to any accuracy and at arbitrarily late times. No settling is assumed. -/
theorem Loop.repaid {f : ℝ → ℝ} (h : Loop r (fun u _ => f u) x y c w z₁ z₂)
    (hf : StrictMono f) (rest : Rest r (fun u _ => f u) (z₁ 0) (z₂ 0))
    {B : ℝ} (hc : ∀ t ≥ 0, c t ≤ B) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t ≥ T, -ε ≤ area r y t := by
  obtain ⟨t, ht, k⟩ := h.not_below hf rest rest.pos₁.le hc (mul_pos r.θ_pos hε) (max T 0)
  refine ⟨t, (le_max_left _ _).trans ht, le_of_mul_le_mul_left ?_ r.θ_pos⟩
  rw [h.area_eq ((le_max_right _ _).trans ht)]
  linarith

/-- **Every excess is repaid** in the same sense. -/
theorem Loop.repaid' {f : ℝ → ℝ} (h : Loop r (fun u _ => f u) x y c w z₁ z₂)
    (hf : StrictMono f) (rest : Rest r (fun u _ => f u) (z₁ 0) (z₂ 0))
    {B : ℝ} (hc : ∀ t ≥ 0, -B ≤ c t) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t ≥ T, area r y t ≤ ε := by
  obtain ⟨t, ht, k⟩ := h.not_above hf rest hc (mul_pos r.θ_pos hε) (max T 0)
  refine ⟨t, (le_max_left _ _).trans ht, le_of_mul_le_mul_left ?_ r.θ_pos⟩
  rw [h.area_eq ((le_max_right _ _).trans ht)]
  linarith

/-- If the output never exceeds the target but is once below it, the stored error drops by
a fixed amount for good. -/
theorem Loop.drop (h : Loop r F x y c w z₁ z₂) (hy : ∀ t ≥ 0, y t ≤ r.target)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (dip : y t₀ < r.target) :
    ∃ ε > 0, ∀ t ≥ t₀ + 1, z₂ t - z₁ t ≤ z₂ 0 - z₁ 0 - ε := by
  have anti : AntitoneOn (fun t => z₂ t - z₁ t) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => r.θ * (y t - r.target))
      (convex_Ici 0) h.stored.continuousOn (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht ⊢
      exact (h.stored t (le_of_lt ht)).mono Ioi_subset_Ici_self
    · rw [interior_Ici] at ht
      nlinarith [hy t (le_of_lt ht), r.θ_pos]
  have strict : z₂ (t₀ + 1) - z₁ (t₀ + 1) < z₂ t₀ - z₁ t₀ := by
    refine lt_of_le_of_ne (anti ht₀ (by simp; linarith) (by linarith)) fun e => ?_
    -- Otherwise the stored error is flat on the interval, so its rate at `t₀` is zero.
    have flat : ∀ s ∈ Icc t₀ (t₀ + 1), z₂ s - z₁ s = z₂ t₀ - z₁ t₀ := fun s hs =>
      le_antisymm (anti ht₀ (ht₀.trans hs.1) hs.1)
        (e ▸ anti (ht₀.trans hs.1) (by simp; linarith) hs.2)
    have sub : Icc t₀ (t₀ + 1) ⊆ Ici (0 : ℝ) := fun s hs => ht₀.trans hs.1
    have mem : t₀ ∈ Icc t₀ (t₀ + 1) := ⟨le_rfl, by linarith⟩
    have d1 := (h.stored t₀ ht₀).mono sub
    have d2 : HasDerivWithinAt (fun t => z₂ t - z₁ t) 0 (Icc t₀ (t₀ + 1)) t₀ :=
      (hasDerivWithinAt_const t₀ _ (z₂ t₀ - z₁ t₀)).congr flat rfl
    have := (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + 1) t₀ mem).eq_deriv _ d1 d2
    nlinarith [r.θ_pos]
  refine ⟨z₂ t₀ - z₁ t₀ - (z₂ (t₀ + 1) - z₁ (t₀ + 1)), by linarith, fun t ht => ?_⟩
  have h1 := anti (self_mem_Ici (a := (0 : ℝ))) ht₀ ht₀
  have h2 := anti (show (0 : ℝ) ≤ t₀ + 1 by linarith) (show (0 : ℝ) ≤ t by linarith) ht
  simp only at h1 h2
  linarith

/-- Production may use both species: more `z₁` never lowers it, more `z₂` never raises it,
and changing both in the helpful direction raises it. -/
structure Law (F : ℝ → ℝ → ℝ) : Prop where
  mono : ∀ ⦃u u' v v'⦄, 0 ≤ u → u ≤ u' → 0 ≤ v' → v' ≤ v → F u v ≤ F u' v'
  strict : ∀ ⦃u u' v v'⦄, 0 ≤ u → u < u' → 0 ≤ v' → v' < v → F u v < F u' v'

/-- **Every rescue overshoots.** Start at rest and remove a bounded amount of output in any
way at all. If the output is ever below target, it is later or earlier above target. -/
theorem Loop.overshoot (h : Loop r F x y c w z₁ z₂) (hF : Law F)
    (rest : Rest r F (z₁ 0) (z₂ 0)) (pos : ∀ t ≥ 0, 0 ≤ z₂ t)
    {B : ℝ} (hc : ∀ t ≥ 0, c t ≤ B) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (dip : y t₀ < r.target) :
    ∃ t ≥ 0, r.target < y t := by
  by_contra no
  push Not at no
  obtain ⟨ε, hε, low⟩ := h.drop no ht₀ dip
  have hT : (0 : ℝ) ≤ t₀ + 1 := by linarith
  obtain ⟨Z₁, hZ₁, U, hU, above⟩ := ends_above (r := r) rest.pos₁ rest.pos₂ rest.balance hε hT
    (fun t ht => h.nonneg₁ rest.pos₁.le t (hT.trans ht)) h.dz₁ (fun _ _ => le_rfl)
    (fun t ht => by linarith [low t ht])
  obtain ⟨Z₂, Z₂0, hZ₂, V, hV, below⟩ := ends_below (r := r) (z := z₂) (p := z₁)
    rest.pos₂ rest.pos₁ (by linarith [rest.balance]) hε (hT.trans hU)
    h.dz₂ (fun t ht => by
      have := mul_le_mul_of_nonneg_left (no t (hT.trans (hU.trans ht))) r.θ_pos.le
      rw [r.sense] at this
      linarith [mul_right_comm r.η (z₁ t) (z₂ t)])
    (fun t ht => by linarith [low t (hU.trans ht)])
  have hV0 := hT.trans (hU.trans hV)
  obtain ⟨σ, hσ, W, hW, supply⟩ := h.supply_above (ρ := F Z₁ Z₂ - F (z₁ 0) (z₂ 0)) hV0
    (sub_pos.mpr (hF.strict rest.pos₁.le hZ₁ Z₂0.le hZ₂)) fun t ht => by
      linarith [rest.supply, hF.mono (rest.pos₁.le.trans hZ₁.le) (above t (hV.trans ht))
        (pos t (hV0.trans ht)) (below t ht)]
  have hW0 := hV0.trans hW
  obtain ⟨S, hS, big⟩ := (show Moves (fun t => y t + c t) fun t => x t - r.δ * y t from
    fun t ht => ((h.dy t ht).add (h.dc t ht)).congr_deriv (by ring)).passes hW0 hσ
    (fun t ht => by nlinarith [supply t ht, no t (hW0.trans ht), r.δ_pos]) (r.target + B + 1)
  linarith [big S le_rfl, no S (hW0.trans hS), hc S (hW0.trans hS)]

end Rebound
