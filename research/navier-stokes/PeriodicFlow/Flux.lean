import PeriodicFlow.Convolution
import Mathlib.Tactic.Module
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Spectral velocity and nonlinear acceleration, with the factor |k| removed. -/
noncomputable section
namespace PeriodicFlow

variable {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def mass (a : G → E) := ∑' k, ‖a k‖
def velocity (r : G → ℝ) (z : G → E) := fun k => r k • z k
def drag (r : G → ℝ) (z : G → E) := ∑' k, r k ^ 2 * ‖z k‖
def heat (a : G → E) (s : ℝ) := fun k => Real.exp (-s) • a k

omit [InnerProductSpace ℂ E] in
theorem mass_nonneg (a : G → E) : 0 ≤ mass a := tsum_nonneg fun _ => norm_nonneg _
omit [InnerProductSpace ℂ E] in
theorem drag_nonneg (r : G → ℝ) (z : G → E) : 0 ≤ drag r z :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)

theorem interpolate_modes (r : G → ℝ) (z : G → E) (hr : ∀ k, 0 ≤ r k)
    (hx : Summable fun k => ‖z k‖) (hy : Summable fun k => r k ^ 2 * ‖z k‖) :
    (Summable fun k => ‖velocity r z k‖) ∧ mass (velocity r z) ≤ Real.sqrt (mass z * drag r z) := by
  have bound (s : Finset G) :
      ∑ k ∈ s, ‖velocity r z k‖ ≤ Real.sqrt (mass z * drag r z) := by
    have nonneg (k : G) := mul_nonneg (sq_nonneg (r k)) (norm_nonneg (z k))
    have step := Real.sum_sqrt_mul_sqrt_le s (fun k => norm_nonneg (z k)) nonneg
    have eq (k : G) : ‖velocity r z k‖ =
        Real.sqrt ‖z k‖ * Real.sqrt (r k ^ 2 * ‖z k‖) := by
      rw [velocity, norm_smul, Real.norm_of_nonneg (hr k), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (hr k), mul_left_comm, ← sq, Real.sq_sqrt (norm_nonneg _)]
    simp_rw [eq]
    refine step.trans ?_
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (hx.sum_le_tsum s (fun _ _ => norm_nonneg _))
      (hy.sum_le_tsum s (fun k _ => nonneg k)) (Finset.sum_nonneg fun k _ => nonneg k)
      (mass_nonneg z)
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) bound,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) bound⟩

omit [InnerProductSpace ℂ E] in
theorem mass_add (a b : G → E) (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖) :
    (Summable fun k => ‖(a + b) k‖) ∧ mass (a + b) ≤ mass a + mass b := by
  have h := Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => norm_add_le (a k) (b k))
    (ha.add hb)
  refine ⟨h, ?_⟩
  unfold mass
  rw [← ha.tsum_add hb]
  exact h.tsum_le_tsum (fun k => norm_add_le _ _) (ha.add hb)

theorem heat_mass (a : G → E) (s : ℝ) (ha : Summable fun k => ‖a k‖) :
    (Summable fun k => ‖heat a s k‖) ∧ mass (heat a s) = Real.exp (-s) * mass a := by
  simp only [heat, mass, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ⟨ha.mul_left _, tsum_mul_left⟩

variable [AddCommGroup G] [DecidableEq G] [CompleteSpace E]

def bilinear (n a b : G → E) := fun k => ∑' p, weightedPair n a b k p
def flux (n a : G → E) := fun k => (-Complex.I) • bilinear n a a k

omit [CompleteSpace E] in
theorem flux_norm (n a : G → E) (k : G) : ‖flux n a k‖ = ‖bilinear n a a k‖ := by
  simp [flux, norm_smul]

theorem flux_series (n a : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1) (ha : Summable fun k => ‖a k‖) :
    (Summable fun k => ‖flux n a k‖) ∧ mass (flux n a) = mass (bilinear n a a) := by
  simp only [flux_norm, mass, and_true]
  exact (convolution_bound n a a hn ha ha).2.1

theorem bilinear_add_left (n a b c : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1)
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (hc : Summable fun k => ‖c k‖) :
    bilinear n (a + b) c = bilinear n a c + bilinear n b c := by
  funext k
  rw [Pi.add_apply, bilinear, bilinear, bilinear,
    ← ((convolution_bound n a c hn ha hc).1 k).tsum_add
      ((convolution_bound n b c hn hb hc).1 k)]
  apply tsum_congr
  intro p
  by_cases hk : k = 0
  · simp [weightedPair, hk]
  simp only [weightedPair, hk, ↓reduceIte, Pi.add_apply, leray, inner_add_right, add_smul, smul_add,
    smul_sub]
  abel

theorem bilinear_add_right (n a b c : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1)
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (hc : Summable fun k => ‖c k‖) :
    bilinear n a (b + c) = bilinear n a b + bilinear n a c := by
  funext k
  rw [Pi.add_apply, bilinear, bilinear, bilinear,
    ← ((convolution_bound n a b hn ha hb).1 k).tsum_add
      ((convolution_bound n a c hn ha hc).1 k)]
  apply tsum_congr
  intro p
  by_cases hk : k = 0
  · simp [weightedPair, hk]
  simp only [weightedPair, hk, ↓reduceIte, Pi.add_apply, leray, inner_add_right, add_smul, smul_add,
    smul_sub]
  abel

theorem heat_bilinear (n a : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1)
    (ha : Summable fun k => ‖a k‖) (s : ℝ) :
    mass (bilinear n (heat a s) (heat a s)) = Real.exp (-2 * s) * mass (bilinear n a a) := by
  have eq (k p : G) : weightedPair n (heat a s) (heat a s) k p =
      Real.exp (-2 * s) • weightedPair n a a k p := by
    by_cases hk : k = 0
    · simp [weightedPair, hk]
    rw [show -2 * s = -s + -s by ring, Real.exp_add, mul_smul]
    simp only [weightedPair, hk, ↓reduceIte, heat, leray, ← Complex.coe_smul, inner_smul_right,
      mul_smul, smul_add, smul_sub]
    module
  have he (k : G) : bilinear n (heat a s) (heat a s) k =
      Real.exp (-2 * s) • bilinear n a a k := by
    unfold bilinear
    simp_rw [eq]
    exact ((convolution_bound n a a hn ha ha).1 k).tsum_const_smul _
  simp only [mass, he, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, tsum_mul_left]

theorem flux_add_bound (n a b : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1)
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖) :
    mass (flux n (a + b)) ≤ mass (bilinear n a a) + mass a * mass b + mass b ^ 2 / 2 := by
  rw [(flux_series n _ hn (mass_add _ _ ha hb).1).2,
    bilinear_add_left n a b _ hn ha hb (mass_add _ _ ha hb).1,
    bilinear_add_right n a a b hn ha ha hb, bilinear_add_right n b a b hn hb ha hb]
  have aa := (convolution_bound n a a hn ha ha).2
  have ab := (convolution_bound n a b hn ha hb).2
  have ba := (convolution_bound n b a hn hb ha).2
  have bb := (convolution_bound n b b hn hb hb).2
  have x := mass_add (bilinear n a a) (bilinear n a b) aa.1 ab.1
  have y := mass_add (bilinear n b a) (bilinear n b b) ba.1 bb.1
  refine (mass_add _ _ x.1 y.1).2.trans ((add_le_add x.2 y.2).trans ?_)
  unfold mass bilinear
  linarith only [ab.2, ba.2, bb.2]

theorem flux_bound (n a : G → E) (r : G → ℝ) (z : G → E) (s L R : ℝ)
    (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k) (ha : Summable fun k => ‖a k‖)
    (hL : mass a ≤ L) (hR : mass (bilinear n a a) ≤ 5 * R / 7)
    (hx : Summable fun k => ‖z k‖) (hy : Summable fun k => r k ^ 2 * ‖z k‖) :
    mass (flux n (heat a s + velocity r z)) ≤
      (5 * R / 7) * Real.exp (-2 * s) + (L * Real.exp (-s)) * Real.sqrt (mass z * drag r z) +
        mass z / 2 * drag r z := by
  obtain ⟨hb, hi⟩ := interpolate_modes r z hr hx hy
  obtain ⟨hv, hv'⟩ := heat_mass a s ha
  refine (flux_add_bound n _ _ hn hv hb).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [heat_bilinear n a hn ha, mul_comm]
    exact mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
  · rw [hv', mul_comm (Real.exp _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le) hi (mass_nonneg _)
      (mul_nonneg ((mass_nonneg _).trans hL) (Real.exp_pos _).le)
  · have h := pow_le_pow_left₀ (mass_nonneg _) hi 2
    rw [Real.sq_sqrt (mul_nonneg (mass_nonneg _) (drag_nonneg _ _))] at h
    linarith

end PeriodicFlow
