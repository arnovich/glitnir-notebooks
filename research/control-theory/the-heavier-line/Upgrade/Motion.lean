import Upgrade.Capacity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import MathlibExt.Analysis.ODE.MaximalSolution

/-! The swing equation: existence, settling near the locked state, and the upgrade. -/

namespace Upgrade
open Real Set Filter Topology

/-- A damped linear response to a vanishing input vanishes. -/
theorem damped_tendsto_zero {y e : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hy : ∀ t, 0 < t → HasDerivAt y (e t - a * y t) t) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  have upper : ∀ (y e : ℝ → ℝ), (∀ t, 0 < t → HasDerivAt y (e t - a * y t) t) →
      Tendsto e atTop (𝓝 0) → ∀ ε > 0, ∀ᶠ t in atTop, y t < ε := by
    intro y e hy he ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((he.eventually_lt_const (show 0 < a * (ε / 2) by positivity)).and
      (eventually_gt_atTop 0))
    let w := fun t => exp (a * t) * (y t - ε / 2)
    have hw (t) (ht : T ≤ t) : HasDerivAt w (exp (a * t) * (e t - a * (ε / 2))) t := by
      have h1 : HasDerivAt (fun t => exp (a * t)) (exp (a * t) * a) t := by
        simpa using ((hasDerivAt_id t).const_mul a).exp
      refine (h1.mul ((hy t (hT t ht).2).sub_const (ε / 2))).congr_deriv ?_
      ring
    have hanti : AntitoneOn w (Ici T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
        (fun t ht => (hw t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hw t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have := (hT t (interior_subset ht)).1
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
    have hlim : Tendsto (fun t => w T * exp (-(a * t))) atTop (𝓝 0) := by
      have h : Tendsto (fun t => a * t) atTop atTop := tendsto_id.const_mul_atTop ha
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (w T)
    filter_upwards [hlim.eventually_lt_const (half_pos hε), eventually_ge_atTop T] with t h1 h2
    have h3 : w t ≤ w T := hanti self_mem_Ici h2 h2
    have h4 : y t - ε / 2 = w t * exp (-(a * t)) := by
      simp only [w]
      rw [mul_right_comm, ← exp_add]
      simp
    have h5 := mul_le_mul_of_nonneg_right h3 (exp_pos (-(a * t))).le
    linarith
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h1 := upper y e hy he ε hε
  have h2 := upper (fun t => -y t) (fun t => -e t)
    (fun t ht => (hy t ht).neg.congr_deriv (by ring)) (by simpa using he.neg) ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨T, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  have := hT t ht.le
  constructor <;> linarith [this.1, this.2]

/-- If a function and its derivative both converge, the derivative tends to zero. -/
theorem deriv_limit_zero {f g : ℝ → ℝ} {L l : ℝ} (hf : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (h : Tendsto f atTop (𝓝 L)) (hg : Tendsto g atTop (𝓝 l)) : l = 0 := by
  have key (n : ℕ) : ∃ c ∈ Ioo ((n : ℝ) + 1) (n + 2), g c = f (n + 2) - f (n + 1) := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g (show (n : ℝ) + 1 < n + 2 by linarith)
      (fun t ht => (hf t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hf t (by linarith [ht.1]))
    refine ⟨c, hc, he.trans ?_⟩
    rw [show (n : ℝ) + 2 - (n + 1) = 1 by ring, div_one]
  choose c hc he using key
  have hinf : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [(hc n).1]) tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => f (n + 2) - f (n + 1)) atTop (𝓝 (L - L)) :=
    (h.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).sub
      (h.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  rw [sub_self] at h1
  refine tendsto_nhds_unique (hg.comp hinf) (h1.congr fun n => (he n).symm)

/-- The potential of one line around its operating angle α grows at least quadratically. -/
theorem well {α d : ℝ} (hc : 0 < cos α) (hs : 0 ≤ sin α) (hd : |d| ≤ cos α / 4) :
    cos α / 10 * d ^ 2 ≤ cos α - cos (α + d) - sin α * d ∧
      cos α - cos (α + d) - sin α * d ≤ d ^ 2 := by
  have hc1 := cos_le_one α
  have hs1 := sin_le_one α
  have hd1 : |d| ≤ 1 / 4 := by linarith
  have hlow := one_sub_sq_div_two_le_cos (x := d)
  have hup := cos_le_one_sub_mul_cos_sq (x := d) (hd1.trans (by linarith [pi_gt_three]))
  have hpi : 1 / 5 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_lt_d2, pi_gt_three]
  have hcube : |sin d - d| ≤ |d| ^ 3 / 6 := by
    rcases lt_trichotomy d 0 with h | rfl | h
    · have h1 := sin_gt_sub_cube (neg_pos.mpr h)
      have h2 := sin_lt (neg_pos.mpr h)
      rw [sin_neg] at h1 h2
      rw [abs_of_neg h, abs_le]
      constructor <;> linarith
    · simp
    · have h1 := sin_gt_sub_cube h
      have h2 := sin_lt h
      rw [abs_of_pos h, abs_le]
      constructor <;> linarith
  have hcube' : |d| ^ 3 / 6 ≤ cos α / 24 * d ^ 2 := by
    rw [← sq_abs d]
    nlinarith [sq_nonneg |d|]
  have he : cos α - cos (α + d) - sin α * d = cos α * (1 - cos d) + sin α * (sin d - d) := by
    rw [cos_add]; ring
  have hp : |sin α * (sin d - d)| ≤ cos α / 24 * d ^ 2 := by
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (hcube.trans hcube')
  rw [abs_le] at hp
  rw [he]
  have hb : 1 / 5 * d ^ 2 ≤ 1 - cos d := by nlinarith [sq_nonneg d]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hb hc.le, sq_nonneg d, mul_nonneg hc.le (sq_nonneg d)]
  · nlinarith [mul_le_mul_of_nonneg_left hlow hc.le, sq_nonneg d, mul_nonneg hc.le (sq_nonneg d)]

/-- Injected power: P at the source, −P at the sink. -/
def load (P : ℝ) : Phases := ![P, 0, 0, -P]

/-- Net power leaving each node through the lines. -/
noncomputable def leaving (k : Lines) (θ : Phases) : Phases :=
  ![k 0 * sin (θ 0 - θ 1) + k 2 * sin (θ 0 - θ 2),
    -surplusA k θ, -surplusB k θ,
    -(k 1 * sin (θ 1 - θ 3)) - k 3 * sin (θ 2 - θ 3)]

/-- The swing equation with inertias m and damping d for all positive times. -/
structure Swing (k : Lines) (P : ℝ) (m : Phases) (d : ℝ) (θ ω : ℝ → Phases) : Prop where
  phase : ∀ t ≥ 0, ∀ j, HasDerivWithinAt (fun t => θ t j) (ω t j) (Ici 0) t
  speed : ∀ t ≥ 0, ∀ j,
    HasDerivWithinAt (fun t => ω t j) ((load P j - leaving k (θ t) j - d * ω t j) / m j) (Ici 0) t

/-- The phases settle if every phase difference converges. -/
def Settles (θ : ℝ → Phases) : Prop :=
  ∀ i j, ∃ L, Tendsto (fun t => θ t i - θ t j) atTop (𝓝 L)

theorem leaving_sum (k : Lines) (θ : Phases) : ∑ j, leaving k θ j = 0 := by
  simp [Fin.sum_univ_four, leaving, surplusA, surplusB]
  ring

/-- If the demanded power is not carried by any locked state, no motion settles. -/
theorem never_settles {k : Lines} {P : ℝ} (hP : P ∉ carried k) {m : Phases} (hm : ∀ j, 0 < m j)
    {d : ℝ} (hd : 0 < d) {θ ω : ℝ → Phases} (h : Swing k P m d θ ω) : ¬ Settles θ := by
  intro hs
  have hθ (t) (ht : 0 < t) (j) : HasDerivAt (fun t => θ t j) (ω t j) t :=
    (h.phase t ht.le j).hasDerivAt (Ici_mem_nhds ht)
  have hω (t) (ht : 0 < t) (j) := (h.speed t ht.le j).hasDerivAt (Ici_mem_nhds ht)
  choose L hL using hs
  -- phases measured from the sink
  let φ : Phases := fun j => L j 3
  have hφ (i j) : Tendsto (fun t => θ t i - θ t j) atTop (𝓝 (φ i - φ j)) := by
    refine ((hL i 3).sub (hL j 3)).congr fun t => by ring
  have hl (j) : Tendsto (fun t => leaving k (θ t) j) atTop (𝓝 (leaving k φ j)) := by
    have hsin (i j) := (continuous_sin.tendsto _).comp (hφ i j)
    fin_cases j <;> simp only [leaving, surplusA, surplusB]
    · exact ((hsin 0 1).const_mul _).add ((hsin 0 2).const_mul _)
    · exact (((hsin 0 1).const_mul _).sub ((hsin 1 3).const_mul _)).neg
    · exact (((hsin 0 2).const_mul _).sub ((hsin 2 3).const_mul _)).neg
    · exact ((hsin 1 3).const_mul _).neg.sub ((hsin 2 3).const_mul _)
  let r : Phases := fun j => load P j - leaving k φ j
  have hr (j) : Tendsto (fun t => ω t j) atTop (𝓝 (r j / d)) := by
    have hz := damped_tendsto_zero (y := fun t => ω t j - r j / d)
      (e := fun t => (leaving k φ j - leaving k (θ t) j) / m j) (a := d / m j)
      (div_pos hd (hm j)) (fun t ht => ((hω t ht j).sub_const _).congr_deriv (by
        have := (hm j).ne'
        have := hd.ne'
        simp only [r]
        field_simp
        ring)) (by simpa using ((hl j).const_sub (leaving k φ j)).div_const (m j))
    simpa using hz.add_const (r j / d)
  have heq (i j) : r i = r j := by
    have := deriv_limit_zero (fun t ht => (hθ t ht i).sub (hθ t ht j)) (hL i j)
      ((hr i).sub (hr j))
    have hd' := hd.ne'
    field_simp at this
    linarith
  have hsum : ∑ j, r j = 0 := by
    simp only [r, Finset.sum_sub_distrib, leaving_sum]
    simp [load, Fin.sum_univ_four]
  have hz (j) : r j = 0 := by
    rw [Fin.sum_univ_four, heq 0 j, heq 1 j, heq 2 j, heq 3 j] at hsum
    linarith
  refine hP ⟨φ, ?_, ?_, ?_⟩
  · have := hz 1; simp [r, load, leaving] at this; exact this
  · have := hz 2; simp [r, load, leaving] at this; exact this
  · have := hz 0; simp only [r, load, leaving, Matrix.cons_val_zero] at this
    unfold sent; linarith

/-- Existence of some Lipschitz constant. -/
def Lip {E : Type*} [PseudoEMetricSpace E] (f : E → ℝ) : Prop := ∃ K, LipschitzWith K f

section
variable {E : Type*} [PseudoEMetricSpace E] {f g : E → ℝ}
theorem Lip.add (hf : Lip f) (hg : Lip g) : Lip (fun x => f x + g x) :=
  let ⟨_, h⟩ := hf; let ⟨_, h'⟩ := hg; ⟨_, h.add h'⟩
theorem Lip.sub (hf : Lip f) (hg : Lip g) : Lip (fun x => f x - g x) :=
  let ⟨_, h⟩ := hf; let ⟨_, h'⟩ := hg; ⟨_, h.sub h'⟩
theorem Lip.neg (hf : Lip f) : Lip (fun x => -f x) := let ⟨_, h⟩ := hf; ⟨_, h.neg⟩
theorem Lip.const (c : ℝ) : Lip (fun _ : E => c) := ⟨0, LipschitzWith.const c⟩
theorem Lip.sin (hf : Lip f) : Lip (fun x => Real.sin (f x)) :=
  let ⟨_, h⟩ := hf; ⟨_, Real.lipschitzWith_sin.comp h⟩
theorem Lip.mul_left (c : ℝ) (hf : Lip f) : Lip (fun x => c * f x) :=
  let ⟨_, h⟩ := hf; ⟨_, (lipschitzWith_smul c).comp h⟩
end

/-- The first-order field of the swing equation. -/
noncomputable def swingField (k : Lines) (P : ℝ) (m : Phases) (d : ℝ) (z : Phases × Phases) :
    Phases × Phases :=
  (z.2, fun j => (load P j - leaving k z.1 j - d * z.2 j) / m j)

theorem swingField_lipschitz (k : Lines) (P : ℝ) (m : Phases) (d : ℝ) :
    ∃ L, LipschitzWith L (swingField k P m d) := by
  have h1 (j) : Lip (fun z : Phases × Phases => z.1 j) :=
    ⟨_, (LipschitzWith.eval j).comp LipschitzWith.prod_fst⟩
  have h2 (j) : Lip (fun z : Phases × Phases => z.2 j) :=
    ⟨_, (LipschitzWith.eval j).comp LipschitzWith.prod_snd⟩
  have hs (a : ℝ) (i j) : Lip (fun z : Phases × Phases => a * sin (z.1 i - z.1 j)) :=
    (((h1 i).sub (h1 j)).sin).mul_left a
  have hl (j) : Lip (fun z : Phases × Phases => leaving k z.1 j) := by
    fin_cases j
    · exact (hs _ _ _).add (hs _ _ _)
    · exact ((hs _ _ _).sub (hs _ _ _)).neg
    · exact ((hs _ _ _).sub (hs _ _ _)).neg
    · exact (hs _ _ _).neg.sub (hs _ _ _)
  have hF (j) : Lip (fun z => (swingField k P m d z).2 j) := by
    have := (((Lip.const (load P j)).sub (hl j)).sub ((h2 j).mul_left d)).mul_left (m j)⁻¹
    simpa only [swingField, div_eq_inv_mul] using this
  choose K hK using hF
  refine ⟨max 1 (∑ j, K j), ?_⟩
  refine LipschitzWith.prodMk LipschitzWith.prod_snd ?_
  exact LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).mpr fun j =>
    ((hK j).dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ j)))
      dist_nonneg)

/-- The swing equation has a motion from every initial state. -/
theorem swing_exists (k : Lines) (P : ℝ) (m : Phases) (d : ℝ) (θ₀ ω₀ : Phases) :
    ∃ θ ω, Swing k P m d θ ω ∧ θ 0 = θ₀ ∧ ω 0 = ω₀ := by
  obtain ⟨L, hL⟩ := swingField_lipschitz k P m d
  obtain ⟨z, ⟨h0, hz⟩, -⟩ := MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ => swingField k P m d) 0 (θ₀, ω₀) _ (hL.continuous.comp continuous_snd) (fun _ => hL)
  refine ⟨fun t => (z t).1, fun t => (z t).2, ⟨fun t _ j => ?_, fun t _ j => ?_⟩, by simp [h0],
    by simp [h0]⟩
  · exact (hasDerivAt_pi.mp (hz t).fst j).hasDerivWithinAt
  · exact (hasDerivAt_pi.mp (hz t).snd j).hasDerivWithinAt

/-- Two motions from the same initial state agree at all later times. -/
theorem swing_unique {k : Lines} {P : ℝ} {m : Phases} {d : ℝ} {θ ω θ' ω' : ℝ → Phases}
    (h : Swing k P m d θ ω) (h' : Swing k P m d θ' ω') (hθ : θ 0 = θ' 0) (hω : ω 0 = ω' 0) :
    ∀ t ≥ 0, θ t = θ' t ∧ ω t = ω' t := by
  obtain ⟨L, hL⟩ := swingField_lipschitz k P m d
  have hs {θ ω : ℝ → Phases} (h : Swing k P m d θ ω) (t) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun t => (θ t, ω t)) (swingField k P m d (θ t, ω t)) (Ici t) t :=
    ((hasDerivWithinAt_pi.mpr (h.phase t ht)).prodMk
      (hasDerivWithinAt_pi.mpr (h.speed t ht))).mono (Ici_subset_Ici.mpr ht)
  have hc {θ ω : ℝ → Phases} (h : Swing k P m d θ ω) (T : ℝ) :
      ContinuousOn (fun t => (θ t, ω t)) (Icc 0 T) := fun t ht =>
    ((hasDerivWithinAt_pi.mpr (h.phase t ht.1)).prodMk
      (hasDerivWithinAt_pi.mpr (h.speed t ht.1))).continuousWithinAt.mono Icc_subset_Ici_self
  intro t ht
  have := ODE_solution_unique (v := fun _ => swingField k P m d) (fun _ => hL) (hc h t)
    (fun s hs' => hs h s hs'.1) (hc h' t) (fun s hs' => hs h' s hs'.1)
    (by simp [hθ, hω]) ⟨ht, le_rfl⟩
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- Phase differences across the four lines. -/
def across (θ : Phases) : Lines := ![θ 0 - θ 1, θ 1 - θ 3, θ 0 - θ 2, θ 2 - θ 3]

/-- Kinetic energy plus the potential of the four lines around the angle α. -/
noncomputable def energy (m : Phases) (α : ℝ) (θ ω : Phases) : ℝ :=
  ∑ j, m j * ω j ^ 2 / 2 + ∑ j, (cos α - cos (across θ j) - sin α * (across θ j - α))

theorem energy_deriv {P : ℝ} {m : Phases} (hm : ∀ j, 0 < m j) {d : ℝ} {θ ω : ℝ → Phases}
    (h : Swing 1 P m d θ ω) {α : ℝ} (hα : 2 * sin α = P) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => energy m α (θ t) (ω t)) (-(d * ∑ j, ω t j ^ 2)) (Ici 0) t := by
  have hx (j) : HasDerivWithinAt (fun t => across (θ t) j) (across (ω t) j) (Ici 0) t := by
    fin_cases j
    · exact (h.phase t ht 0).sub (h.phase t ht 1)
    · exact (h.phase t ht 1).sub (h.phase t ht 3)
    · exact (h.phase t ht 0).sub (h.phase t ht 2)
    · exact (h.phase t ht 2).sub (h.phase t ht 3)
  have hk := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    (((h.speed t ht j).fun_pow 2).const_mul (m j)).div_const 2
  have hp := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    (((hx j).cos.const_sub (cos α)).sub (((hx j).sub_const α).const_mul (sin α)))
  refine (hk.add hp).congr_deriv ?_
  have h0 := (hm 0).ne'
  have h1 := (hm 1).ne'
  have h2 := (hm 2).ne'
  have h3 := (hm 3).ne'
  simp [Fin.sum_univ_four, across, load, leaving, surplusA, surplusB, ← hα]
  field_simp
  ring

/-- With four equal lines every load below two has a locked state that keeps
nearby motions nearby for all time. -/
theorem balanced_stable {P : ℝ} (hP : 0 ≤ P) (hP2 : P < 2) {m : Phases} (hm : ∀ j, 0 < m j)
    {d : ℝ} (hd : 0 ≤ d) :
    ∀ ε > 0, ∃ δ > 0, ∀ θ ω, Swing 1 P m d θ ω →
      (∀ j, |ω 0 j| < δ ∧ |across (θ 0) j - arcsin (P / 2)| < δ) →
      ∀ t ≥ 0, ∀ j, |ω t j| < ε ∧ |across (θ t) j - arcsin (P / 2)| < ε := by
  intro ε hε
  set α := arcsin (P / 2)
  have hs : sin α = P / 2 := sin_arcsin (by linarith) (by linarith)
  have hs0 : 0 ≤ sin α := by rw [hs]; linarith
  have hc : 0 < cos α := by
    rw [cos_arcsin]
    exact sqrt_pos.mpr (by nlinarith)
  -- smaller tolerance on the angles
  let r := min (ε / 2) (cos α / 4)
  have hr : 0 < r := by simp only [r]; positivity
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ > 0, ∀ j, μ ≤ m j :=
    ⟨Finset.univ.inf' Finset.univ_nonempty m, by simpa using hm,
      fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
  let η := min (cos α / 10 * r ^ 2) (μ * ε ^ 2 / 2)
  have hη : 0 < η := by simp only [η]; positivity
  let S := ∑ j, m j / 2 + 4
  have hS : 0 < S := by
    have : 0 ≤ ∑ j, m j / 2 := Finset.sum_nonneg fun j _ => (half_pos (hm j)).le
    simp only [S]; linarith
  obtain ⟨δ, hδ0, hδr, hδ1, hδη⟩ : ∃ δ > 0, δ < r ∧ δ ≤ 1 ∧ δ * S < η := by
    refine ⟨min (r / 2) (min 1 (η / (2 * S))), by positivity, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have : min (r / 2) (min 1 (η / (2 * S))) ≤ η / (2 * S) :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc _ ≤ η / (2 * S) * S := mul_le_mul_of_nonneg_right this hS.le
        _ = η / 2 := by field_simp
        _ < η := by linarith
  refine ⟨δ, hδ0, fun θ ω h hi t ht => ?_⟩
  let H := fun t => energy m α (θ t) (ω t)
  have hd' := energy_deriv hm h (α := α) (by rw [hs]; ring)
  have hanti : AntitoneOn H (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd' t ht).continuousWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).mono interior_subset) fun t _ => ?_
    have : 0 ≤ ∑ j, ω t j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact neg_nonpos.mpr (mul_nonneg hd this)
  have hwell {x : ℝ} (hx : |x - α| ≤ r) : cos α / 10 * (x - α) ^ 2 ≤
      cos α - cos x - sin α * (x - α) ∧ cos α - cos x - sin α * (x - α) ≤ (x - α) ^ 2 := by
    simpa using well (d := x - α) hc hs0 (hx.trans (min_le_right _ _))
  have hH0 : H 0 < η := by
    refine lt_of_le_of_lt ?_ hδη
    have e : δ * S = ∑ j, m j / 2 * δ + ∑ _j : Fin 4, δ := by
      simp only [S, ← Finset.sum_mul]; simp; ring
    rw [e]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
    · have h1 : ω 0 j ^ 2 ≤ δ := by
        rw [← sq_abs]
        nlinarith [(hi j).1, abs_nonneg (ω 0 j)]
      nlinarith [hm j]
    · refine (hwell ((hi j).2.trans hδr).le).2.trans ?_
      rw [← sq_abs]
      nlinarith [(hi j).2, abs_nonneg (across (θ 0) j - α)]
  have hHt (s) (hs : 0 ≤ s) : H s < η := (hanti self_mem_Ici hs hs).trans_lt hH0
  have hcont (j) : ContinuousOn (fun t => |across (θ t) j - α|) (Ici 0) := by
    have hθ (i) : ContinuousOn (fun t => θ t i) (Ici 0) := fun s hs =>
      (h.phase s hs i).continuousWithinAt
    refine ContinuousOn.abs (ContinuousOn.sub ?_ continuousOn_const)
    fin_cases j
    · exact (hθ 0).sub (hθ 1)
    · exact (hθ 1).sub (hθ 3)
    · exact (hθ 0).sub (hθ 2)
    · exact (hθ 2).sub (hθ 3)
  have hkin (s) (j) : 0 ≤ m j * ω s j ^ 2 / 2 := by have := hm j; positivity
  let g := fun t => Finset.univ.sup' Finset.univ_nonempty fun j => |across (θ t) j - α|
  have hg : ContinuousOn g (Ici 0) :=
    ContinuousOn.finset_sup'_apply _ fun j _ => hcont j
  have hgj (s j) : |across (θ s) j - α| ≤ g s :=
    Finset.le_sup' (fun j => |across (θ s) j - α|) (Finset.mem_univ j)
  have hbox : g t < r := by
    by_contra! hge
    have hg0 : g 0 < r := (Finset.sup'_lt_iff _).mpr fun j _ => (hi j).2.trans hδr
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc ht (hg.mono Icc_subset_Ici_self)
      ⟨hg0.le, hge⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun j => |across (θ s) j - α|
    have hj' : |across (θ s) j - α| = r := hj.symm.trans hsr
    have hin (i) := hwell ((hgj s i).trans_eq hsr)
    have h1 : cos α / 10 * r ^ 2 ≤
        ∑ j, (cos α - cos (across (θ s) j) - sin α * (across (θ s) j - α)) := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => le_trans (by positivity) (hin i).1)
        (Finset.mem_univ j))
      have := (hin j).1
      rwa [← sq_abs, hj'] at this
    have h2 := hHt s hs.1
    have h3 : 0 ≤ ∑ j, m j * ω s j ^ 2 / 2 := Finset.sum_nonneg fun j _ => hkin s j
    have h4 : η ≤ cos α / 10 * r ^ 2 := min_le_left _ _
    simp only [H, energy] at h2
    linarith
  intro j
  refine ⟨?_, ((hgj t j).trans_lt hbox).trans hrε⟩
  have h1 : 0 ≤ ∑ j, (cos α - cos (across (θ t) j) - sin α * (across (θ t) j - α)) :=
    Finset.sum_nonneg fun i _ => le_trans (by positivity) (hwell ((hgj t i).trans hbox.le)).1
  have h2 := hHt t ht
  have h3 := Finset.single_le_sum (fun j _ => hkin t j) (Finset.mem_univ j)
  have h4 : η ≤ μ * ε ^ 2 / 2 := min_le_right _ _
  simp only [H, energy] at h2
  have h5 : m j * ω t j ^ 2 < μ * ε ^ 2 := by linarith
  have h6 : ω t j ^ 2 < ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hμ j) (sq_nonneg (ω t j))
    exact lt_of_mul_lt_mul_left (this.trans_lt h5) hμ0.le
  exact abs_lt_of_sq_lt_sq h6 hε.le

/-- If f converges and its derivative is Lipschitz, the derivative tends to zero. -/
theorem lipschitz_deriv_zero {f g : ℝ → ℝ} {L K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ t, 0 < t → HasDerivAt f (g t) t) (h : Tendsto f atTop (𝓝 L))
    (hg : ∀ s t, 0 < s → 0 < t → |g s - g t| ≤ K * |s - t|) : Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  let a := ε / (2 * (K + 1))
  have ha : 0 < a := by positivity
  have h1 : Tendsto (fun t => f (t + a) - f t) atTop (𝓝 0) := by
    simpa using (h.comp (tendsto_atTop_add_const_right _ a tendsto_id)).sub h
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((h1.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 2 * a by positivity))).and
      (eventually_gt_atTop 0))
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨h2, h0⟩ := hT t ht.le
  rw [Real.dist_eq, sub_zero] at h2
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g (show t < t + a by linarith)
    (fun s hs => (hf s (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun s hs => hf s (by linarith [hs.1]))
  rw [add_sub_cancel_left] at he
  have h3 : |g c| < ε / 2 := by
    rw [he, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    exact h2
  have h4 : |g t - g c| ≤ ε / 2 := by
    refine (hg t c h0 (by linarith [hc.1])).trans ?_
    have : |t - c| ≤ a := by rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
    calc K * |t - c| ≤ (K + 1) * a := by gcongr; linarith
      _ = ε / 2 := by simp only [a]; field_simp
  rw [Real.dist_eq, sub_zero]
  calc |g t| = |g t - g c + g c| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith

/-- A function with a bounded derivative on the positive times is Lipschitz there. -/
theorem lipschitz_of_deriv {f g : ℝ → ℝ} {C : ℝ} (hf : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hg : ∀ t, 0 < t → |g t| ≤ C) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    |f s - f t| ≤ C * |s - t| :=
  (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hf x hx).hasDerivWithinAt) hg ht hs

theorem abs_leaving_le (θ : Phases) (j) : |leaving 1 θ j| ≤ 2 := by
  have h (x : ℝ) := abs_le.mp (abs_sin_le_one x)
  rw [abs_le]
  fin_cases j <;> simp [leaving, surplusA, surplusB]
  all_goals
    constructor <;>
    linarith [(h (θ 0 - θ 1)).1, (h (θ 0 - θ 1)).2, (h (θ 0 - θ 2)).1, (h (θ 0 - θ 2)).2,
      (h (θ 1 - θ 3)).1, (h (θ 1 - θ 3)).2, (h (θ 2 - θ 3)).1, (h (θ 2 - θ 3)).2]

theorem leaving_sub_le (θ φ : Phases) {C : ℝ} (hC : ∀ j, |θ j - φ j| ≤ C) (j) :
    |leaving 1 θ j - leaving 1 φ j| ≤ 4 * C := by
  have h (a b) : |sin (θ a - θ b) - sin (φ a - φ b)| ≤ 2 * C := by
    have h1 := Real.lipschitzWith_sin.dist_le_mul (θ a - θ b) (φ a - φ b)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    refine h1.trans ?_
    have := abs_le.mp (hC a)
    have := abs_le.mp (hC b)
    rw [abs_le]; constructor <;> linarith
  have h01 := abs_le.mp (h 0 1)
  have h02 := abs_le.mp (h 0 2)
  have h13 := abs_le.mp (h 1 3)
  have h23 := abs_le.mp (h 2 3)
  rw [abs_le]
  fin_cases j <;> simp [leaving, surplusA, surplusB] <;> constructor <;> linarith

/-- Near α the sine separates angles at a rate of at least half of cos α. -/
theorem sin_expands {α x y : ℝ} (hc : 0 < cos α)
    (hx : x ∈ Icc (α - cos α / 4) (α + cos α / 4)) (hy : y ∈ Icc (α - cos α / 4) (α + cos α / 4)) :
    cos α * |x - y| ≤ 2 * |sin x - sin y| := by
  have hm : MonotoneOn (fun x => sin x - cos α / 2 * x) (Icc (α - cos α / 4) (α + cos α / 4)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop)
      (fun x _ => ((hasDerivAt_sin x).sub ((hasDerivAt_id x).const_mul _)).hasDerivWithinAt) ?_
    intro x hx
    have hx := interior_subset hx
    have h1 := Real.lipschitzWith_cos.dist_le_mul x α
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    have h2 : |x - α| ≤ cos α / 4 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have := (abs_le.mp (h1.trans h2)).1
    simp
    linarith
  rcases le_total x y with h | h
  · have h1 := hm hx hy h
    simp only at h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]
    linarith
  · have h1 := hm hy hx h
    simp only at h1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]
    linarith

/-- With four equal lines and a load below two, every motion that starts close
enough to the locked state settles to it. -/
theorem balanced_settles {P : ℝ} (hP : 0 ≤ P) (hP2 : P < 2) {m : Phases} (hm : ∀ j, 0 < m j)
    {d : ℝ} (hd : 0 < d) :
    ∃ δ > 0, ∀ θ ω, Swing 1 P m d θ ω →
      (∀ j, |ω 0 j| < δ ∧ |across (θ 0) j - arcsin (P / 2)| < δ) →
      (∀ j, Tendsto (fun t => ω t j) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun t => across (θ t) j) atTop (𝓝 (arcsin (P / 2))) := by
  set α := arcsin (P / 2)
  have hs : sin α = P / 2 := sin_arcsin (by linarith) (by linarith)
  have hs0 : 0 ≤ sin α := by rw [hs]; linarith
  have hc : 0 < cos α := by rw [cos_arcsin]; exact sqrt_pos.mpr (by nlinarith)
  have hα0 : 0 ≤ α := arcsin_nonneg.mpr (by linarith)
  have hα1 : α < π / 2 := arcsin_lt_pi_div_two.mpr (by linarith)
  let ε := min (cos α / 4) (π / 2 - α)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by linarith [cos_le_one α])
  obtain ⟨δ, hδ, hstab⟩ := balanced_stable hP hP2 hm hd.le ε hε
  refine ⟨δ, hδ, fun θ ω h hi => ?_⟩
  have near := hstab θ ω h hi
  have hθ (t) (ht : 0 < t) (j) : HasDerivAt (fun t => θ t j) (ω t j) t :=
    (h.phase t ht.le j).hasDerivAt (Ici_mem_nhds ht)
  have hω (t) (ht : 0 < t) (j) := (h.speed t ht.le j).hasDerivAt (Ici_mem_nhds ht)
  have hω1 (t) (ht : 0 < t) (j) : |ω t j| ≤ 1 := (near t ht.le j).1.le.trans hε1
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ > 0, ∀ j, μ ≤ m j :=
    ⟨Finset.univ.inf' Finset.univ_nonempty m, by simpa using hm,
      fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
  have hload (j) : |load P j| ≤ 2 := by
    fin_cases j <;> simp [load, abs_of_nonneg hP, hP2.le]
  have hacc (t) (ht : 0 < t) (j) :
      |(load P j - leaving 1 (θ t) j - d * ω t j) / m j| ≤ (4 + d) / μ := by
    rw [abs_div, abs_of_pos (hm j)]
    refine div_le_div₀ (by positivity) ?_ hμ0 (hμ j)
    have h1 := abs_le.mp (hload j)
    have h2 := abs_le.mp (abs_leaving_le (θ t) j)
    have h3 := abs_le.mp (hω1 t ht j)
    rw [abs_le]; constructor <;> nlinarith
  have hωL (j) := lipschitz_of_deriv (fun t ht => hω t ht j) (fun t ht => hacc t ht j)
  have hθL (j) := lipschitz_of_deriv (fun t ht => hθ t ht j) (fun t ht => hω1 t ht j)
  have hwell {t : ℝ} (ht : 0 ≤ t) (j) := well (d := across (θ t) j - α) hc hs0
    ((near t ht j).2.le.trans (min_le_left _ _))
  -- the energy converges, so the frequencies vanish
  let H := fun t => energy m α (θ t) (ω t)
  have hd' (t) (ht : 0 < t) := (energy_deriv hm h (α := α) (by rw [hs]; ring) t ht.le).hasDerivAt
    (Ici_mem_nhds ht)
  have hanti : AntitoneOn H (Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun t ht => (hd' t (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd' t (zero_lt_one.trans_le (interior_subset ht))).hasDerivWithinAt) fun t _ => ?_
    have : 0 ≤ ∑ j, ω t j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact neg_nonpos.mpr (mul_nonneg hd.le this)
  have hH0 (t) (ht : 0 ≤ t) : 0 ≤ H t := by
    refine add_nonneg (Finset.sum_nonneg fun j _ => by have := hm j; positivity)
      (Finset.sum_nonneg fun j _ => ?_)
    have := (hwell ht j).1
    rw [add_sub_cancel] at this
    exact le_trans (by positivity) this
  obtain ⟨L, hL⟩ : ∃ L, Tendsto H atTop (𝓝 L) := by
    have hA : Antitone fun t => H (max t 1) := fun s t hst =>
      hanti (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _)) (max_le_max_right _ hst)
    refine ⟨_, (tendsto_atTop_ciInf hA ⟨0, ?_⟩).congr' ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hH0 _ (zero_le_one.trans (le_max_right _ _))
    · filter_upwards [eventually_ge_atTop 1] with t ht
      rw [max_eq_left ht]
  have hC : 0 ≤ (4 + d) / μ := by positivity
  have hdiss := lipschitz_deriv_zero (K := d * (4 * (2 * ((4 + d) / μ)))) (by positivity)
    hd' hL fun s t hs ht => by
      have hj (j) : |ω s j ^ 2 - ω t j ^ 2| ≤ 2 * ((4 + d) / μ) * |s - t| := by
        rw [sq_sub_sq, abs_mul]
        have h1 : |ω s j + ω t j| ≤ 2 :=
          (abs_add_le _ _).trans (by linarith [hω1 s hs j, hω1 t ht j])
        calc _ ≤ 2 * ((4 + d) / μ * |s - t|) :=
              mul_le_mul h1 (hωL j s t hs ht) (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      have he : -(d * ∑ j, ω s j ^ 2) - -(d * ∑ j, ω t j ^ 2) =
          -(d * ∑ j, (ω s j ^ 2 - ω t j ^ 2)) := by rw [Finset.sum_sub_distrib]; ring
      rw [he, abs_neg, abs_mul, abs_of_pos hd]
      have : |∑ j, (ω s j ^ 2 - ω t j ^ 2)| ≤ 4 * (2 * ((4 + d) / μ) * |s - t|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ => hj j).trans_eq (by simp))
      calc _ ≤ d * (4 * (2 * ((4 + d) / μ) * |s - t|)) := by gcongr
        _ = _ := by ring
  have hsum : Tendsto (fun t => ∑ j, ω t j ^ 2) atTop (𝓝 0) := by
    have := hdiss.const_mul (-d⁻¹)
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    field_simp
  have hω0 (j) : Tendsto (fun t => ω t j) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => ω t j ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun t => sq_nonneg _)
        (fun t => Finset.single_le_sum (f := fun j => ω t j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)) hsum
    have h2 := (continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, sqrt_sq_eq_abs, sqrt_zero] at h2
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h2
  refine ⟨hω0, ?_⟩
  -- the accelerations vanish as well, so the limit is balanced
  have hbal (j) : Tendsto (fun t => load P j - leaving 1 (θ t) j) atTop (𝓝 0) := by
    have h1 := lipschitz_deriv_zero (K := (4 + d * ((4 + d) / μ)) / μ) (by positivity)
      (fun t ht => hω t ht j) (hω0 j) fun s t hs ht => by
        rw [← sub_div, abs_div, abs_of_pos (hm j), div_mul_eq_mul_div]
        refine div_le_div₀ (by positivity) ?_ hμ0 (hμ j)
        have h2 := abs_le.mp (leaving_sub_le (θ s) (θ t) (fun i => hθL i s t hs ht) j)
        have h3 := abs_le.mp (hωL j s t hs ht)
        have h4 := mul_le_mul_of_nonneg_left h3.1 hd.le
        have h5 := mul_le_mul_of_nonneg_left h3.2 hd.le
        rw [abs_le]; constructor <;> linarith
    have h2 := (h1.const_mul (m j)).add ((hω0 j).const_mul d)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun t => ?_
    have := (hm j).ne'
    field_simp
    ring
  -- sines determine angles in the box, so the angles converge to α
  have hx (t) (ht : 0 ≤ t) (j) : across (θ t) j ∈ Icc (α - cos α / 4) (α + cos α / 4) := by
    have := abs_le.mp ((near t ht j).2.le.trans (min_le_left _ _))
    constructor <;> linarith [this.1, this.2]
  have hαm : α ∈ Icc (α - cos α / 4) (α + cos α / 4) := by constructor <;> linarith
  have hinv {u v : ℝ → ℝ} (hu : ∀ t, 0 ≤ t → u t ∈ Icc (α - cos α / 4) (α + cos α / 4))
      (hv : ∀ t, 0 ≤ t → v t ∈ Icc (α - cos α / 4) (α + cos α / 4))
      (huv : Tendsto (fun t => sin (u t) - sin (v t)) atTop (𝓝 0)) :
      Tendsto (fun t => u t - v t) atTop (𝓝 0) := by
    have h1 := ((tendsto_zero_iff_abs_tendsto_zero _).mp huv).const_mul (2 / cos α)
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs, Function.comp_apply, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [sin_expands hc (hu t ht) (hv t ht)]
  have b0 := hbal 0
  have b1 := hbal 1
  have b2 := hbal 2
  have e01 : Tendsto (fun t => sin (across (θ t) 0) - sin (across (θ t) 1)) atTop (𝓝 0) :=
    b1.congr fun t => by simp [load, leaving, surplusA, across]
  have e23 : Tendsto (fun t => sin (across (θ t) 2) - sin (across (θ t) 3)) atTop (𝓝 0) :=
    b2.congr fun t => by simp [load, leaving, surplusB, across]
  have a01 := hinv (fun t ht => hx t ht 0) (fun t ht => hx t ht 1) e01
  have a23 := hinv (fun t ht => hx t ht 2) (fun t ht => hx t ht 3) e23
  have a02 : Tendsto (fun t => across (θ t) 0 - across (θ t) 2) atTop (𝓝 0) := by
    have := (a01.sub a23).div_const 2
    simp only [sub_zero, zero_div] at this
    refine this.congr fun t => ?_
    simp [across]
    ring
  have e02 : Tendsto (fun t => sin (across (θ t) 0) - sin (across (θ t) 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) ((tendsto_zero_iff_abs_tendsto_zero _).mp a02)
    simpa [Real.dist_eq] using
      Real.lipschitzWith_sin.dist_le_mul (across (θ t) 0) (across (θ t) 2)
  have e0 : Tendsto (fun t => sin (across (θ t) 0) - sin α) atTop (𝓝 0) := by
    have := (e02.sub b0).div_const 2
    simp only [sub_zero, zero_div] at this
    refine this.congr fun t => ?_
    simp [load, leaving, across, hs]
    ring
  have a0 : Tendsto (fun t => across (θ t) 0 - α) atTop (𝓝 0) :=
    hinv (fun t ht => hx t ht 0) (fun _ _ => hαm) e0
  have c0 : Tendsto (fun t => across (θ t) 0) atTop (𝓝 α) := by simpa using a0.add_const α
  have c1 : Tendsto (fun t => across (θ t) 1) atTop (𝓝 α) := by simpa using c0.sub a01
  have c2 : Tendsto (fun t => across (θ t) 2) atTop (𝓝 α) := by simpa using c0.sub a02
  have c3 : Tendsto (fun t => across (θ t) 3) atTop (𝓝 α) := by simpa using c2.sub a23
  intro j
  fin_cases j
  exacts [c0, c1, c2, c3]

/-- The upgrade paradox above load 1.9. The equal grid keeps nearby motions
nearby. Doubling or further raising any one line leaves no motion that settles. -/
theorem upgrade_breaks (i : Fin 4) {c : ℝ} (hc : 2 ≤ c) {m : Phases} (hm : ∀ j, 0 < m j) {d : ℝ}
    (hd : 0 < d) {P : ℝ} (hP : 19 / 10 < P) :
    ∀ θ ω, Swing (Function.update 1 i c) P m d θ ω → ¬ Settles θ :=
  fun _ _ h => never_settles (fun hin => (doubled_le hc hin).not_gt hP) hm hd h

/-- If the difference across each line converges, the grid settles. -/
theorem settles_of_across {θ : ℝ → Phases} {α : ℝ}
    (h : ∀ j, Tendsto (fun t => across (θ t) j) atTop (𝓝 α)) : Settles θ := by
  have hs (i) : ∃ L, Tendsto (fun t => θ t i - θ t 3) atTop (𝓝 L) := by
    fin_cases i
    · exact ⟨_, ((h 0).add (h 1)).congr fun t => by simp [across]⟩
    · exact ⟨_, h 1⟩
    · exact ⟨_, h 3⟩
    · exact ⟨0, by simp⟩
  intro i j
  obtain ⟨L, hL⟩ := hs i
  obtain ⟨M, hM⟩ := hs j
  exact ⟨L - M, (hL.sub hM).congr fun t => by ring⟩

end Upgrade
