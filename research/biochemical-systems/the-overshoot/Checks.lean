import OvershootNotebook

/-! Concrete uses of the notebook's claims. -/

open Rebound MeasureTheory

/-- The rates used in the figure: target 2, with all losses at rate one. -/
noncomputable def rates : Rates :=
  ⟨1, 1, 2, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Two sites per unit volume, bound and released at rate one. -/
def two : Sites := ⟨1, 1, 2, by norm_num, by norm_num, by norm_num⟩

theorem target_two : rates.target = 2 := by norm_num [Rates.target, rates]

/-- With gain 1 the controller rests at `z₁ = 2` and `z₂ = 1/10`. -/
theorem rest_one : Rest rates (gain 1) 2 (1 / 10) := by
  constructor <;> norm_num [rates, gain, Rates.target]

/-- That loop has a motion, and its output passes 2. -/
example : ∃ x y c z₁ z₂, Loaded rates (gain 1) two 2 (1 / 10) x y c z₁ z₂ ∧
    ∃ t ≥ 0, 2 < y t := by
  obtain ⟨x, y, c, z₁, z₂, h, -⟩ := Notebook.motion one_pos rest_one two
  exact ⟨x, y, c, z₁, z₂, h, target_two ▸ (Notebook.overshoots one_pos rest_one h).2⟩

/-- Every gain has a resting state, so none is excluded by the hypotheses. -/
example {k : ℝ} (hk : 0 < k) : ∃ a b, Rest rates (gain k) a b := ⟨_, _, gain_rest rates hk⟩

/-- With a constant supply the output stays at or below 2, and the lost area is at most 4/3. -/
example {a b : ℝ} {x y c z₁ z₂ : ℝ → ℝ}
    (rest : Rest rates (fun _ _ => rates.γ * (rates.δ * rates.target)) a b)
    (h : Loaded rates (fun _ _ => rates.γ * (rates.δ * rates.target)) two a b x y c z₁ z₂)
    {t : ℝ} (ht : 0 ≤ t) : y t ≤ 2 ∧ ∫ u in (0 : ℝ)..t, (2 - y u) ≤ 4 / 3 := by
  have bound : two.held rates / rates.δ = 4 / 3 := by
    norm_num [Sites.held, two, rates, Rates.target]
  have := Notebook.constant_supply rest h t ht
  rwa [target_two, bound] at this

/-- Production limited to 3, just above the 2 that the target needs, still overshoots. -/
example : ∃ x y c z₁ z₂ a b, Loaded rates (saturating 3 1) two a b x y c z₁ z₂ ∧
    ∃ t ≥ 0, 2 < y t := by
  obtain ⟨a, b, -, ⟨x, y, c, z₁, z₂, h, d⟩, all⟩ :=
    Notebook.limited (κ := 1) (α := 3) rates two one_pos (by rw [target_two]; norm_num [rates])
  exact ⟨x, y, c, z₁, z₂, a, b, h, target_two ▸ (all x y c z₁ z₂ h d).2⟩
