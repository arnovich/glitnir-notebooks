import PeriodicFlow.SimilarityLimit

/-! A bound on the displacement of one velocity coefficient after its
linear heat decay is factored out. The bound is uniform in the cutoff. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {N S t : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum} {v : ℝ → Wind} {p : ℝ → Scalar}
    (data : PhysicalData Z)

include data

private theorem duration_flux (cut : LogCut N S Z u f) (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) S)
    (k : RefGrid) :
    ‖flux refDirection (velocity frequency (u t)) k‖ ≤ mass Z ^ 2 := by
  let L := (log_finite N).toFinset
  let V := velocity frequency (u t)
  have off (q : RefGrid) (hq : q ∉ L) : V q = 0 := by
    have above : N < frequency q :=
      lt_of_not_ge (fun h => hq ((log_finite _).mem_toFinset.mpr h))
    simp [V,velocity,cut.support t ht q above]
  have drop : ∀ q ∉ L, weightedPair refDirection V V k q = 0 :=
    fun q hq => by simp [weightedPair,off q hq,leray]
  have energy : (∑ q ∈ L, ‖V q‖^2) ≤ mass Z ^ 2 :=
    (cut.decay data hn t ht).trans (visc_squares _ (by simpa using data.rapid 0))
  have shift : (∑ q ∈ L, ‖V (k-q)‖^2) ≤ mass Z ^ 2 :=
    annulus_shift off energy (Equiv.subLeft k)
  rw [flux_norm,bilinear,tsum_eq_sum drop]
  refine (norm_sum_le _ _).trans (le_trans ?_ (b := ∑ q ∈ L, ‖V q‖ * ‖V (k-q)‖) ?_)
  · refine Finset.sum_le_sum fun q _ => ?_
    change ‖weightedPair refDirection V V k q‖ ≤ _
    by_cases zero : k = 0
    · simp [weightedPair,zero,mul_nonneg]
    rw [weightedPair,ite_eq_right zero]
    exact (leray_average (ref_direction_unit k zero) _ _).trans
      (div_le_self (by positivity) (by norm_num))
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)).mp
  rw [sq (mass Z ^ 2)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq L (fun q => ‖V q‖) (fun q => ‖V (k-q)‖)).trans
    (mul_le_mul energy shift (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem duration_mode_cut (cut : LogCut N S Z u f) (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) S)
    (k : RefGrid) (keep : frequency k ≤ N) :
    ‖Real.exp (frequency k ^ 2 * t) • velocity frequency (u t) k - Z k‖ ≤
      Real.exp (frequency k ^ 2 * t) * frequency k * mass Z ^ 2 * t := by
  let d := frequency k ^ 2
  let w := fun s => velocity frequency (u s) k
  let g := fun s => Real.exp (d*s) • w s
  let b := fun s => velocity frequency (flux refDirection (velocity frequency (u s))) k
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have wc : ContinuousOn w (Icc 0 t) := (cut.path.vel.cont k).mono sub
  have gc : ContinuousOn g (Icc 0 t) := by unfold g; fun_prop
  have gd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
      HasDerivAt g (Real.exp (d*s) • b s) s := by
    have mem := Ioo_subset_Ioo (le_refl (0:ℝ)) ht.2 hs
    have vel := (cut.path.eqn k s mem).const_smul (frequency k)
    rw [cut.source s (Ioo_subset_Icc_self mem) k,ite_eq_left keep,smul_sub,
      smul_comm (frequency k)] at vel
    have wd : HasDerivAt w (b s - d • w s) s := vel
    have step := (((hasDerivAt_id' s).const_mul d).exp).smul wd
    simp only [mul_one,smul_sub,smul_smul,sub_add_cancel] at step
    exact step
  have start : g 0 = Z k := by
    simp only [g,w,mul_zero,Real.exp_zero,one_smul,velocity,cut.init,ite_eq_left keep,inverseWeight]
    by_cases h : k = 0
    · simp [h,data.mean]
    exact smul_inv_smul₀ (mt (ref_length_zero k).mp h) _
  let M := Real.exp (d*t) * frequency k * mass Z ^ 2
  have bound : ‖g t - g 0‖ ≤ ∫ _s in (0:ℝ)..t, M := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 gc
      (fun s hs => (gd s hs).differentiableAt.differentiableWithinAt) _ intervalIntegrable_const
    refine Eventually.of_forall fun s hs => ?_
    have nn := frequency_nonneg k
    rw [(gd s hs).deriv,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold b M
    rw [velocity,norm_smul,Real.norm_of_nonneg nn,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le (sq_nonneg _))) nn)
      (duration_flux data cut hn (sub (Ioo_subset_Icc_self hs)) k) (norm_nonneg _) (by positivity)
  rw [start,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t M] at bound
  exact bound

theorem duration_mode (slab : LogSlab (field Z) S v p) (ht : t ∈ Ico (0:ℝ) S) (k : RefGrid) :
    ‖Real.exp (frequency k ^ 2 * t) • coefficient (v t) k - Z k‖ ≤
      Real.exp (frequency k ^ 2 * t) * frequency k * mass Z ^ 2 * t := by
  rcases ht.1.eq_or_lt with zero|pos
  · rw [← zero,slab.trace,extract_mode (by simpa using data.rapid 0)]
    simp
  choose z g cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) (pos.trans ht.2).le
  have lim := similarity_modes cuts data (v := v) (fun _ _ lt => ⟨S,lt,p,slab⟩) ⟨pos,ht.2⟩ k
  obtain ⟨y,_,_,eq⟩ := slab.recover data pos ht.2
  have same : velocity frequency (inverseWeight (coefficient (v t))) k = coefficient (v t) k := by
    rw [← eq t (right_mem_Icc.mpr pos.le)]
    by_cases zero : frequency k = 0
    · simp [velocity,inverseWeight,zero]
    simp [velocity,inverseWeight,smul_smul,zero]
  rw [same] at lim
  have high := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (frequency k)
  exact le_of_tendsto (((tendsto_const_nhds.smul lim).sub tendsto_const_nhds).norm)
    (high.mono fun n large => duration_mode_cut data (cuts n) (by positivity) ⟨pos.le,ht.2.le⟩ k large)

end PeriodicFlow
