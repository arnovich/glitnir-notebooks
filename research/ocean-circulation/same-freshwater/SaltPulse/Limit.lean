import SaltPulse.Release

/-!
# An all-time continuation and its limit

Finite-window uniqueness lets us paste the release solutions without any
compatibility assumptions. The estimates on every finite interval then
give a statement at infinity.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory Filter
open scoped Topology

/-- A baseline history following the end of the pulse. Its own time starts at zero. -/
def After (i : ℝ) (x : ℝ → ℝ) : Prop := ∀ T : ℝ, 0 ≤ T → Release i T x

variable {i z T : ℝ} {x y : ℝ → ℝ}

theorem release_congr (hT : 0 ≤ T) (h : Release i T x) (eq : EqOn x y (Icc 0 T)) :
    Release i T y := by
  refine ⟨(eq ⟨le_rfl,hT⟩).symm.trans h.start,h.ac.congr (by rwa [uIcc_of_le hT]),?_⟩
  have ha : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have hb : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff]
  filter_upwards [h.ode,ha,hb] with t hd hn hm ht
  rw [← eq ht]
  apply (hd ht).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (ht.1.lt_of_ne hn.symm) (ht.2.lt_of_ne hm)] with u hu
  exact (eq hu).symm

/-- One all-time release exists, with uniqueness at every nonnegative time. -/
theorem continuation (hi : -1 ≤ i) :
    ∃ x, After i x ∧ ∀ y, After i y → EqOn x y (Ici 0) := by
  choose v path unique using fun t : ℝ => release_well_posed hi (le_max_right t 0)
  let x (t : ℝ) := v t t
  refine ⟨x,?_,?_⟩
  · intro T hT
    have H := path T
    rw [max_eq_left hT] at H
    apply release_congr hT H
    intro t ht
    have h := H.shorten ht
    have u := unique t
    rw [max_eq_left ht.1] at u
    exact (u _ h ⟨ht.1,le_rfl⟩).symm
  · intro y h t ht
    have u := unique t
    rw [max_eq_left (show 0 ≤ t from ht)] at u
    exact u _ (h t ht) ⟨ht,le_rfl⟩

private theorem exp_limit {a : ℝ} (ha : 0 < a) (C : ℝ)
    (bound : ∀ t : ℝ, 0 ≤ t → (x t-z)^2 ≤ C * Real.exp (-(2*a*t))) :
    Tendsto x atTop (𝓝 z) := by
  have E : Tendsto (fun t : ℝ => Real.exp (-(2*a*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2*a)).mpr tendsto_id))
  have U : Tendsto (fun t : ℝ => C * Real.exp (-(2*a*t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using E.const_mul C
  have N : Tendsto (fun t => (x t-z)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
      (.of_forall fun _ => sq_nonneg _) ((eventually_ge_atTop 0).mono bound)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using N.sqrt

theorem limit_low (hi : -1 ≤ i) (hs : i < 1) (h : After i x) :
    Tendsto x atTop (𝓝 (-1)) :=
  exp_limit (sub_pos.mpr hs) ((i-(-1))^2) fun t ht => recover ht hi hs (h t ht)

theorem limit_high (hi : 1 < i) (h : After i x) :
    Tendsto x atTop (𝓝 (Real.sqrt 31)) :=
  exp_limit (show 0 < (min i 4 - 1)/6 from div_pos (sub_pos.mpr
    (lt_min hi (by norm_num))) (by norm_num)) ((i-Real.sqrt 31)^2)
      fun t ht => reverse ht hi (h t ht)

theorem limit_edge (h : After 1 x) : ∀ t : ℝ, 0 ≤ t → x t = 1 := by
  intro t ht
  have H := invariant ht (by norm_num : (-1:ℝ) ≤ 1) (show (1:ℝ) ∈ Icc 1 1 by norm_num)
    (by rw [ocean_low (by norm_num : (1:ℝ) ≤ 4)]; norm_num)
    (by rw [ocean_low (by norm_num : (1:ℝ) ≤ 4)]; norm_num) (h t ht) t ⟨ht,le_rfl⟩
  exact le_antisymm H.2 H.1

#print axioms continuation
#print axioms limit_low
#print axioms limit_high
end SaltPulse
