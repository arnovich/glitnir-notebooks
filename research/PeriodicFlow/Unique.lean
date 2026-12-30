import PeriodicFlow.Balance
import PeriodicFlow.Compare
import PeriodicFlow.Evolution

/-! Quantitative stability and uniqueness of two regular Fourier evolutions
on their common interval. No criterion on the initial size is required. -/

namespace PeriodicFlow
open Set MeasureTheory

variable {G E : Type*} [AddCommGroup G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {n : G → E} {r : G → ℝ}

/-- Polarize the two quadratic terms before estimating the difference. -/
theorem flux_difference (a b : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1)
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (hd : Summable fun k => ‖(a - b) k‖) :
    mass (flux n a - flux n b) ≤ (mass a + mass b) / 2 * mass (a - b) := by
  have ha' := bilinear_add_left n (a - b) b a hn hd hb ha
  have hb' := bilinear_add_right n b (a - b) b hn hb hd hb
  rw [sub_add_cancel] at ha' hb'
  have eq : bilinear n a a - bilinear n b b =
      bilinear n (a - b) a + bilinear n b (a - b) := by
    rw [ha', hb', ← add_assoc, add_sub_cancel_right]
  have mass_eq : mass (flux n a - flux n b) =
      mass (bilinear n (a - b) a + bilinear n b (a - b)) := by
    rw [← eq]
    simp only [mass, Pi.sub_apply, flux, ← smul_sub, norm_smul, norm_neg, Complex.norm_I,
      one_mul]
  have hda := (convolution_bound n (a - b) a hn hd ha).2
  have hbd := (convolution_bound n b (a - b) hn hb hd).2
  rw [mass_eq]
  refine (mass_add (bilinear n (a - b) a) (bilinear n b (a - b)) hda.1 hbd.1).2.trans ?_
  unfold mass bilinear
  linarith only [hda.2, hbd.2]

private theorem split_difference (a : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a / 2 * Real.sqrt (x * y) ≤ a ^ 2 / 16 * x + y := by
  rw [Real.sqrt_mul hx]
  have h := sq_nonneg (a * Real.sqrt x - 4 * Real.sqrt y)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy] at h
  linarith only [h]

variable [Countable G] {T : ℝ} {u v : ℝ → G → E}

/-- The growth coefficient involves only the velocity masses of the two paths. -/
theorem evolution_stability (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hu : Evolution n r T u) (hv : Evolution n r T v)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    mass (u t - v t) ≤ mass (u 0 - v 0) * Real.exp
      (∫ s in (0 : ℝ)..t, (mass (velocity r (u s)) + mass (velocity r (v s))) ^ 2 / 16) := by
  let z := fun s => u s - v s
  let h := fun s => flux n (velocity r (u s)) - flux n (velocity r (v s))
  let c := fun s => (mass (velocity r (u s)) + mass (velocity r (v s))) ^ 2 / 16
  have hz : Regular T z := hu.reg.sub hv.reg
  have hh : Regular T h := (hu.vel.accel n hn).sub (hv.vel.accel n hn)
  have hd : Regular T (fun s k => (r k ^ 2) • z s k) := by
    simp only [z, Pi.sub_apply, smul_sub]
    exact hu.lap.sub hv.lap
  have deriv (k : G) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (fun t => z t k) (h s k - (r k ^ 2) • z s k) s := by
    convert (hu.eqn k s hs).sub (hv.eqn k s hs) using 1
    simp only [z, h, Pi.sub_apply, smul_sub]
    abel
  have hc : ContinuousOn c (Icc 0 T) :=
    ((hu.vel.total.add hv.vel.total).pow 2).div_const 16
  have hc0 (s : ℝ) (_ : s ∈ Icc (0 : ℝ) t) : 0 ≤ c s := by unfold c; positivity
  have bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      mass (h s) ≤ c s * mass (z s) + drag r (z s) := by
    obtain ⟨hdiff, hi⟩ := interpolate_modes r (z s) hr (hz.series s hs)
      (summable_drag r z hd s hs)
    have diff : velocity r (z s) = velocity r (u s) - velocity r (v s) := by
      funext k
      simp only [velocity, z, Pi.sub_apply, smul_sub]
    rw [diff] at hdiff hi
    refine (flux_difference _ _ hn (hu.vel.series s hs) (hv.vel.series s hs) hdiff).trans ?_
    exact (mul_le_mul_of_nonneg_left hi
      (div_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by norm_num))).trans
        (split_difference _ (mass_nonneg _) (drag_nonneg _ _))
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  refine integral_comparison (mass_nonneg (z 0)) ht.1 (hz.total.mono sub)
    (hc.mono sub) hc0 ?_
  intro s hs
  have smaller := Icc_subset_Icc (le_refl (0 : ℝ)) (sub hs).2
  have hi := ((hc.mul hz.total).mono smaller).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hy := ((continuous_drag r z hd).mono smaller).intervalIntegrable_of_Icc (μ := volume) hs.1
  have cmp := intervalIntegral.integral_mono_on hs.1
    ((hh.total.mono smaller).intervalIntegrable_of_Icc hs.1) (hi.add hy)
    (fun x hx => bound x (smaller hx))
  rw [intervalIntegral.integral_add hi hy] at cmp
  have bal := spectral_balance r z h hz hh hd deriv s (sub hs)
  exact le_of_add_le_add_right ((bal.trans (add_le_add_right cmp _)).trans_eq
    (add_assoc _ _ _).symm)

/-- Equal initial data determine every Fourier mode throughout the common interval. -/
theorem evolution_unique (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hu : Evolution n r T u) (hv : Evolution n r T v) (h0 : u 0 = v 0) :
    ∀ t ∈ Icc (0 : ℝ) T, u t = v t := by
  intro t ht
  have bound := evolution_stability hn hr hu hv t ht
  rw [h0, sub_self, show mass (0 : G → E) = 0 by simp [mass], zero_mul] at bound
  apply sub_eq_zero.mp
  funext k
  exact norm_le_zero_iff.mp
    (((hu.reg.sub hv.reg).series t ht).le_tsum k (fun _ _ => norm_nonneg _) |>.trans bound)

end PeriodicFlow
