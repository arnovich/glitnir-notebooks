import PeriodicFlow.Segment
import PeriodicFlow.SmoothMild

/-! Convert a regular fixed point in velocity variables to the normalized
evolution. The coefficient at zero frequency is constant and never divided. -/

namespace PeriodicFlow
open Set

variable {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Passing from normalized modes to velocities shifts the moment order by one. -/
theorem Rapid.velocities {r : G → ℝ} {x : G → E} (hx : Rapid r x)
    (hr : ∀ k, 0 ≤ r k) : Rapid r (velocity r x) := by
  intro j
  simpa only [velocity, norm_smul, Real.norm_of_nonneg (hr _), pow_succ, mul_assoc]
    using hx (j + 1)

variable [AddCommGroup G] [DecidableEq G]

private noncomputable def normalized (r : G → ℝ) (x : G → E) (a : ℝ → G → E) :=
  fun s k => if k = 0 then x k else (r k)⁻¹ • a s k

private theorem normalized_smooth {r : G → ℝ} {x : G → E} {T : ℝ} {a : ℝ → G → E}
    (hr : ∀ k, 0 ≤ r k) (hr1 : ∀ k ≠ 0, 1 ≤ r k) (hx : Rapid r x)
    (ha : SmoothPath r T a) : SmoothPath r T (normalized r x a) := by
  intro j
  obtain ⟨_, f, hf0, hf, upper⟩ := ha j
  have x0 (k : G) : 0 ≤ r k ^ j * ‖x k‖ := mul_nonneg (pow_nonneg (hr k) j) (norm_nonneg _)
  refine ⟨?_, fun k => r k ^ j * ‖x k‖ + f k,
    fun k => add_nonneg (x0 k) (hf0 k), (hx j).add hf, ?_⟩
  · intro k
    by_cases hk : k = 0
    · simp only [normalized, hk, ↓reduceIte]
      exact continuousOn_const
    · simp only [normalized, hk, ↓reduceIte]
      exact continuousOn_const.smul (continuousOn_const.smul (ha.base.cont k))
  intro s hs k
  by_cases hk : k = 0
  · rw [normalized, ite_eq_left hk, norm_smul, Real.norm_of_nonneg (pow_nonneg (hr k) _)]
    exact le_add_of_nonneg_right (hf0 k)
  · rw [normalized, ite_eq_right hk, smul_comm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hr k))]
    refine le_trans ?_ (le_add_of_nonneg_left (x0 k))
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hr1 k hk))).trans
      (upper s hs k)

/-- Reconstruct a smooth normalized Fourier segment for the original initial data. -/
theorem segment_of_mild [CompleteSpace E] (n : G → E) (r : G → ℝ) (x : G → E)
    (T : ℝ) (a : ℝ → G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr0 : r 0 = 0)
    (hr1 : ∀ k ≠ 0, 1 ≤ r k) (hadd : ∀ k p, r k ≤ r p + r (k - p)) (ht : 0 ≤ T)
    (hu : Rapid r x) (ha : Regular T a)
    (fix : ∀ k, ∀ s ∈ Icc (0 : ℝ) T,
      a s k = damped (r k) (velocity r x k) (fun t => flux n (a t) k) s) :
    ∃ u, Segment n r T u ∧ u 0 = x := by
  have hr (k : G) : 0 ≤ r k := by
    by_cases hk : k = 0
    · exact (hk ▸ hr0).ge
    · exact zero_le_one.trans (hr1 k hk)
  have nonzero (k : G) (hk : k ≠ 0) : r k ≠ 0 := (zero_lt_one.trans_le (hr1 k hk)).ne'
  have smooth := smooth_of_mild n r (velocity r x) T a hn hr hadd (hu.velocities hr) ha fix
  have vel (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : velocity r (normalized r x a s) = a s := by
    funext k
    by_cases hk : k = 0
    · subst k
      rw [fix 0 s hs]
      simp [velocity, hr0, damped]
    · rw [velocity, normalized, ite_eq_right hk, smul_inv_smul₀ (nonzero k hk)]
  refine ⟨normalized r x a, ⟨normalized_smooth hr hr1 hu smooth, ?_⟩, ?_⟩
  · intro k s hs
    rw [vel s (Ioo_subset_Icc_self hs)]
    by_cases hk : k = 0
    · subst k
      simpa [normalized, hr0, flux, bilinear, weightedPair] using hasDerivAt_const s (x 0)
    have hd := damped_deriv (r k) (velocity r x k) hs ((ha.accel n hn).cont k)
    rw [← fix k s (Ioo_subset_Icc_self hs)] at hd
    have da : HasDerivAt (fun t => a t k)
        (r k • flux n (a s) k - (r k ^ 2) • a s k) s :=
      hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2)
        (fun t ht' => fix k t ht'))
    have du := da.const_smul (r k)⁻¹
    rw [smul_sub, inv_smul_smul₀ (nonzero k hk), smul_comm] at du
    simp only [normalized, hk, ↓reduceIte]
    exact du
  · funext k
    by_cases hk : k = 0
    · rw [normalized, ite_eq_left hk]
    · rw [normalized, ite_eq_right hk, fix k 0 (left_mem_Icc.mpr ht), damped_zero,
        velocity, inv_smul_smul₀ (nonzero k hk)]

end PeriodicFlow
