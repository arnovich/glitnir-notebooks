import PeriodicFlow.Regular

/-! Polynomial decay measured by summable moments of Fourier coefficients.
The envelope for each order is uniform over the chosen time interval. -/

namespace PeriodicFlow
open Set

variable {G E : Type*} [NormedAddCommGroup E]

/-- Every nonnegative integer moment of the coefficient norms is summable. -/
def Rapid (r : G → ℝ) (a : G → E) : Prop :=
  ∀ j : ℕ, Summable fun k => r k ^ j * ‖a k‖

variable [InnerProductSpace ℂ E] {r : G → ℝ} {T : ℝ} {a : ℝ → G → E}

/-- Every weighted path has continuous modes and its own summable majorant. -/
def SmoothPath (r : G → ℝ) (T : ℝ) (a : ℝ → G → E) : Prop :=
  ∀ j : ℕ, Regular T (fun s k => (r k ^ j) • a s k)

theorem SmoothPath.base (ha : SmoothPath r T a) : Regular T a := by
  simpa only [pow_zero, one_smul] using ha 0

theorem SmoothPath.atTime (ha : SmoothPath r T a) (hr : ∀ k, 0 ≤ r k)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : Rapid r (a s) := by
  intro j
  simpa only [norm_smul, Real.norm_of_nonneg (pow_nonneg (hr _) j)] using (ha j).series s hs

variable [AddCommGroup G] [DecidableEq G] [CompleteSpace E]

/-- A weight on the output is bounded by the sum of weights on the two inputs.
Split it before summation so an order-j estimate needs only moments zero and j. -/
theorem Regular.moment_accel (ha : Regular T a) (j : ℕ)
    (hj : Regular T (fun s k => (r k ^ j) • a s k))
    (n : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hadd : ∀ k p, r k ≤ r p + r (k - p)) :
    Regular T (fun s k => (r k ^ j) • flux n (a s) k) := by
  obtain ⟨f, hf0, hf, low⟩ := ha.dom
  obtain ⟨g, hg0, hg, high⟩ := hj.dom
  let index := (Equiv.prodComm G G).trans ((Equiv.refl G).prodShear Equiv.subRight)
  let c := (2 : ℝ) ^ (j - 1)
  have hc : 0 ≤ c := by unfold c; positivity
  let bound : G × G → ℝ := fun z =>
    c * (g z.2 * f (z.1 - z.2) + f z.2 * g (z.1 - z.2)) / 2
  have hb : Summable bound := by
    have mix := (hg.mul_of_nonneg hf hg0 hf0).add (hf.mul_of_nonneg hg hf0 hg0)
    exact ((index.summable_iff.mpr mix).mul_left c).div_const 2
  have hb0 : 0 ≤ bound := fun _ => div_nonneg
    (mul_nonneg hc (add_nonneg (mul_nonneg (hg0 _) (hf0 _)) (mul_nonneg (hf0 _) (hg0 _))))
    (by norm_num)
  obtain ⟨fibers, outer⟩ := (summable_prod_of_nonneg hb0).mp hb
  refine ⟨fun k => continuousOn_const.smul ((ha.accel n hn).cont k),
    fun k => ∑' p, bound (k, p), fun k => tsum_nonneg (fun _ => hb0 _), outer, ?_⟩
  intro s hs k
  have upper (p : G) : r p ^ j * ‖a s p‖ ≤ g p := by
    simpa only [norm_smul, Real.norm_of_nonneg (pow_nonneg (hr p) j)] using high s hs p
  have term (p : G) : ‖(r k ^ j) • weightedPair n (a s) (a s) k p‖ ≤ bound (k, p) := by
    by_cases hk : k = 0
    · rw [weightedPair, ite_eq_left hk, smul_zero, norm_zero]
      exact hb0 _
    have rk := (pow_le_pow_left₀ (hr k) (hadd k p) j).trans (add_pow_le (hr p) (hr (k-p)) j)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hr k) j),
      weightedPair, ite_eq_right hk]
    refine (mul_le_mul rk (leray_average (hn k hk) _ _) (norm_nonneg _)
      (mul_nonneg hc (add_nonneg (pow_nonneg (hr p) _) (pow_nonneg (hr (k-p)) _)))).trans ?_
    calc
      _ = c * ((r p ^ j * ‖a s p‖) * ‖a s (k-p)‖ +
          ‖a s p‖ * (r (k-p) ^ j * ‖a s (k-p)‖)) / 2 := by unfold c; ring
      _ ≤ bound (k, p) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hc
        exact add_le_add
          (mul_le_mul (upper p) (low s hs _) (norm_nonneg _) (hg0 _))
          (mul_le_mul (low s hs _) (upper _) (mul_nonneg (pow_nonneg (hr _) _) (norm_nonneg _))
            (hf0 _))
  have hsumm := (convolution_bound n (a s) (a s) hn (ha.series s hs) (ha.series s hs)).1 k
  rw [norm_smul, flux_norm, ← norm_smul, bilinear, ← hsumm.tsum_const_smul]
  have hw := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) term (fibers k)
  exact (norm_tsum_le_tsum_norm hw).trans (hw.tsum_le_tsum term (fibers k))

theorem SmoothPath.accel (ha : SmoothPath r T a) (n : G → E)
    (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hadd : ∀ k p, r k ≤ r p + r (k - p)) : SmoothPath r T (fun s => flux n (a s)) :=
  fun j => ha.base.moment_accel j (ha j) n hn hr hadd

end PeriodicFlow
