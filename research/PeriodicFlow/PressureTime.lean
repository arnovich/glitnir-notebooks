import PeriodicFlow.PressureField
import PeriodicFlow.JointClosed
import PeriodicFlow.TemporalBasis

/-! The inverse frequency in the pressure cancels the derivative in transport.
The resulting quadratic multiplier is bounded uniformly across the lattice.
We embed scalar coefficients in component zero to reuse the time jet calculus. -/

noncomputable section
namespace PeriodicFlow
open Set
open scoped InnerProductSpace ContDiff

private def unitCol : RefSpace := EuclideanSpace.single 0 1

private theorem unit_norm : ‖unitCol‖ = 1 := by
  rw [unitCol, EuclideanSpace.single, PiLp.norm_single, norm_one]

private def pressureTerm (a : Spectrum) (k p : RefGrid) : RefSpace :=
  (-(⟪refDirection k, a p⟫_ℂ * ⟪refDirection k, a (k-p)⟫_ℂ)) • unitCol

private def pressureVector (a : Spectrum) : Spectrum :=
  fun k => ∑' p, pressureTerm a k p

private theorem pressure_term_norm (a : Spectrum) (k p : RefGrid) :
    ‖pressureTerm a k p‖ ≤ ‖a p‖ * ‖a (k-p)‖ := by
  have hn : ‖refDirection k‖ ≤ 1 := by
    by_cases hk : k = 0
    · simp [refDirection, hk, (ref_length_zero _).mpr rfl]
    exact (ref_direction_unit k hk).le
  have hi (z : RefSpace) : ‖⟪refDirection k,z⟫_ℂ‖ ≤ ‖z‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  rw [pressureTerm, norm_smul, unit_norm, mul_one, norm_neg, norm_mul]
  exact mul_le_mul (hi _) (hi _) (norm_nonneg _) (norm_nonneg _)

private theorem pressure_vector_eq {a : Spectrum} (ha : Rapid frequency a) (k : RefGrid) :
    pressureVector a k = pressureMode a k • unitCol := by
  obtain ⟨hs, ht⟩ := pressure_transport (product_summable ha) k
  have he : pressureMode a k = -⟪refDirection k, ∑' p, orderedInteraction a k p⟫_ℂ := by
    by_cases hk : k = 0
    · rw [hk, pressure_mean]
      simp [refDirection, (ref_length_zero _).mpr rfl]
    have hn : (frequency k : ℂ) ≠ 0 := by
      exact_mod_cast (show frequency k ≠ 0 from mt (ref_length_zero k).mp hk)
    rw [pressureMode, ht, inner_smul_right, ← mul_assoc,
      mul_mul_mul_comm Complex.I _ Complex.I _, Complex.I_mul_I, inv_mul_cancel₀ hn,
      mul_one, neg_one_mul]
  have hi := (innerSL ℂ (refDirection k)).summable hs
  rw [he, ← innerSL_apply_apply, ContinuousLinearMap.map_tsum _ hs,
    ← tsum_neg, ← hi.neg.tsum_smul_const]
  apply tsum_congr
  intro p
  rw [pressureTerm, innerSL_apply_apply, orderedInteraction, inner_smul_right]

variable {T : ℝ} {a b : ℝ → Spectrum}

/-- A summable majorant for the weighted double series, uniform in time. -/
private theorem pressure_majorant (ha : SmoothPath frequency T a) (j : ℕ) :
    ∃ B : RefGrid × RefGrid → ℝ, 0 ≤ B ∧ Summable B ∧
      ∀ s ∈ Icc (0:ℝ) T, ∀ k p, frequency k ^ j * ‖pressureTerm (a s) k p‖ ≤ B (k,p) := by
  obtain ⟨f, hf0, hf, low⟩ := ha.base.dom
  obtain ⟨g, hg0, hg, high⟩ := (ha j).dom
  let index := (Equiv.prodComm RefGrid RefGrid).trans ((Equiv.refl RefGrid).prodShear Equiv.subRight)
  let c := (2 : ℝ) ^ (j-1)
  have hc : 0 ≤ c := by unfold c; positivity
  let B : RefGrid × RefGrid → ℝ := fun z =>
    c * (g z.2 * f (z.1 - z.2) + f z.2 * g (z.1 - z.2))
  have hs : Summable B := by
    have mix := (hg.mul_of_nonneg hf hg0 hf0).add (hf.mul_of_nonneg hg hf0 hg0)
    exact (index.summable_iff.mpr mix).mul_left c
  refine ⟨B, fun _ => mul_nonneg hc
    (add_nonneg (mul_nonneg (hg0 _) (hf0 _)) (mul_nonneg (hf0 _) (hg0 _))), hs, ?_⟩
  intro s ht k p
  have up (q : RefGrid) : frequency q ^ j * ‖a s q‖ ≤ g q := by
    simpa only [norm_smul, Real.norm_of_nonneg (pow_nonneg (frequency_nonneg q) j)]
      using high s ht q
  have fp := frequency_nonneg p
  have fq := frequency_nonneg (k-p)
  have rk := (pow_le_pow_left₀ (frequency_nonneg k) (ref_length_add k p) j).trans
    (add_pow_le fp fq j)
  refine (mul_le_mul rk (pressure_term_norm _ _ _) (norm_nonneg _)
    (mul_nonneg hc (add_nonneg (pow_nonneg fp _) (pow_nonneg fq _)))).trans ?_
  calc
    _ = c * ((frequency p ^ j * ‖a s p‖) * ‖a s (k-p)‖ +
        ‖a s p‖ * (frequency (k-p) ^ j * ‖a s (k-p)‖)) := by unfold c frequency; ring
    _ ≤ B (k,p) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact add_le_add
        (mul_le_mul (up p) (low s ht _) (norm_nonneg _) (hg0 _))
        (mul_le_mul (low s ht _) (up _) (mul_nonneg (pow_nonneg fq _) (norm_nonneg _)) (hf0 _))

private theorem pressure_fiber (ha : SmoothPath frequency T a) (k : RefGrid) :
    ∃ f : RefGrid → ℝ, Summable f ∧
      ∀ p, ∀ s ∈ Icc (0:ℝ) T, ‖pressureTerm (a s) k p‖ ≤ f p := by
  obtain ⟨B, _, hs, hb⟩ := pressure_majorant ha 0
  exact ⟨_, hs.prod_factor k, fun p s ht => by
    simpa only [pow_zero, one_mul] using hb s ht k p⟩

private theorem pressure_path (ha : SmoothPath frequency T a) :
    SmoothPath frequency T (fun s => pressureVector (a s)) := by
  intro j
  obtain ⟨B, hn, hs, hb⟩ := pressure_majorant ha j
  obtain ⟨fiber, outer⟩ := (summable_prod_of_nonneg hn).mp hs
  refine ⟨?_, fun k => ∑' p, B (k,p), fun k => tsum_nonneg fun p => hn _, outer, ?_⟩
  · intro k
    obtain ⟨f, hf, upper⟩ := pressure_fiber ha k
    apply (continuousOn_const (c := frequency k ^ j)).smul
    apply continuousOn_tsum (f := fun p s => pressureTerm (a s) k p) _ hf upper
    intro p
    have hp := ha.base.cont p
    have hq := ha.base.cont (k-p)
    unfold pressureTerm
    fun_prop
  · intro s ht k
    change ‖(frequency k ^ j) • pressureVector (a s) k‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (frequency_nonneg _) _), pressureVector]
    obtain ⟨f, hf, upper⟩ := pressure_fiber ha k
    have h₀ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => upper p s ht) hf
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm h₀)
      (pow_nonneg (frequency_nonneg _) _)).trans ?_
    rw [← tsum_mul_left]
    exact (h₀.mul_left _).tsum_le_tsum (hb s ht k) (fiber k)

private theorem pressure_term_deriv (k p : RefGrid) (t : ℝ)
    (diff : ∀ q, HasDerivAt (fun z => a z q) (b t q) t) :
    HasDerivAt (fun z => pressureTerm (a z) k p)
      (pressureTerm (a t + b t) k p - pressureTerm (a t) k p -
        pressureTerm (b t) k p) t := by
  have hd (q : RefGrid) : HasDerivAt (fun z => ⟪refDirection k,a z q⟫_ℂ)
      ⟪refDirection k,b t q⟫_ℂ t := by
    simpa only [inner_zero_left, add_zero] using
      HasDerivAt.inner ℂ (hasDerivAt_const t (refDirection k)) (diff q)
  convert ((hd p).mul (hd (k-p))).neg.smul_const unitCol using 1
  · rfl
  simp only [pressureTerm, Pi.add_apply, inner_add_right, ← sub_smul]
  congr 1
  ring

private theorem pressure_deriv (ha : SmoothPath frequency T a) (hb : SmoothPath frequency T b)
    (diff : ∀ k, ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt (fun z => a z k) (b s k) s)
    (k : RefGrid) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun z => pressureVector (a z) k)
      ((pressureVector (a t + b t) - pressureVector (a t) - pressureVector (b t)) k) t := by
  obtain ⟨f, hf, fm⟩ := pressure_fiber ha k
  obtain ⟨g, hg, gm⟩ := pressure_fiber hb k
  obtain ⟨h, hh, hm⟩ := pressure_fiber (ha.add hb) k
  have hc := Ioo_subset_Icc_self ht
  have sa := hf.of_norm_bounded (fun p => fm p t hc)
  have sb := hg.of_norm_bounded (fun p => gm p t hc)
  have sab := hh.of_norm_bounded (fun p => hm p t hc)
  have d := hasDerivAt_tsum_of_isPreconnected
    (g := fun p z => pressureTerm (a z) k p)
    (g' := fun p z => pressureTerm (a z + b z) k p - pressureTerm (a z) k p -
      pressureTerm (b z) k p)
    ((hh.add hf).add hg) isOpen_Ioo isPreconnected_Ioo
    (fun p s hs => pressure_term_deriv (a := a) (b := b) k p s (fun q => diff q s hs))
    (fun p s hs => (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hm p s (Ioo_subset_Icc_self hs))
        (fm p s (Ioo_subset_Icc_self hs)))) (gm p s (Ioo_subset_Icc_self hs))))
    ht sa ht
  rw [(sab.sub sa).tsum_sub sb, sab.tsum_sub sa] at d
  exact d

private theorem pressure_jets {n : ℕ} (ha : TimeJet T n a) :
    TimeJet T n (fun t => pressureVector (a t)) := by
  induction n generalizing a with
  | zero => exact pressure_path ha.base
  | succ n ih =>
    have prev := ha.pred
    obtain ⟨smooth, b, d, jet⟩ := ha
    refine ⟨pressure_path smooth, (fun t => pressureVector (a t + b t) -
      pressureVector (a t) - pressureVector (b t)), pressure_deriv smooth jet.base d, ?_⟩
    exact ((ih (prev.add jet)).sub (ih prev)).sub (ih jet)

private def coordinateZero : RefSpace →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).restrictScalars ℝ

private theorem pressure_lift {v : Spectrum} (hv : Rapid frequency v)
    (x : Fin 3 → ℝ) : pressure v x = coordinateZero (field (pressureVector v) x) := by
  have hr : Rapid frequency (pressureVector v) := by
    intro j
    simpa only [pressure_vector_eq hv, norm_smul, unit_norm, mul_one]
      using pressure_rapid hv j
  have ht := (rapid_field_sum hr x).mapL coordinateZero
  rw [← ht.tsum_eq]
  apply tsum_congr
  intro k
  change _ = (refCharacter k x • pressureVector v k) 0
  rw [pressure_vector_eq hv]
  simp [unitCol, EuclideanSpace.single]

/-- Joint smoothness of the mean-zero pressure at positive times. -/
theorem joint_pressure (jets : ∀ n : ℕ, TimeJet T n a) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => pressure (a z.1) z.2)
      (Ioo 0 T ×ˢ univ) := by
  have h := joint_field (fun n => pressure_jets (jets n))
  refine (coordinateZero.contDiff.comp_contDiffOn h).congr ?_
  intro z hz
  exact pressure_lift ((jets 0).base.atTime frequency_nonneg z.1 (Ioo_subset_Icc_self hz.1)) z.2

/-- At fixed position, all one-sided time derivatives also extend to the endpoints. -/
theorem temporal_pressure (jets : ∀ n : ℕ, TimeJet T n a) (ht : 0 < T) (x : Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (fun s => pressure (a s) x) (Icc 0 T) := by
  rw [contDiffOn_infty]
  intro n
  have h := (pressure_jets (jets n)).field_order ht x
  refine (coordinateZero.contDiff.comp_contDiffOn h).congr ?_
  intro s hs
  exact pressure_lift ((jets 0).base.atTime frequency_nonneg s hs) x

/-- Joint smoothness through the initial time, using derivatives within the slab. -/
theorem pressure_closed (jets : ∀ n : ℕ, TimeJet T n a) (ht : 0 < T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => pressure (a z.1) z.2)
      (Icc 0 T ×ˢ univ) := by
  have h := joint_closed (fun n => pressure_jets (jets n)) ht
  refine (coordinateZero.contDiff.comp_contDiffOn h).congr ?_
  intro z hz
  exact pressure_lift ((jets 0).base.atTime frequency_nonneg z.1 hz.1) z.2

end PeriodicFlow
