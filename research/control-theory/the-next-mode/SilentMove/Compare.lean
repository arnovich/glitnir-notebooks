import SilentMove.Disk
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Testing a change of phase against real polynomials

Two weighted averages that agree on all cosines agree on every polynomial
of the real coordinate. The proof uses the elementary cosine recurrence. -/

noncomputable section
namespace CircleGate
open Real MeasureTheory Metric Set
open scoped ComplexConjugate

def wave (f : ℝ → ℂ) (k : ℕ) (t : ℝ) := ((f t)^k).re
def product (f : ℝ → ℂ) (k p : ℕ) (t : ℝ) := wave f k t * (f t).re ^ p

theorem product_cont {f : ℝ → ℂ} (hf : Continuous f) (k p : ℕ) :
    Continuous (product f k p) := by
  unfold product wave
  fun_prop

theorem coef_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (j : ℕ) :
    coef (fun t => f t + g t) j = coef f j + coef g j := by
  unfold coef
  simp_rw [add_mul]
  exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem coef_const (a : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    coef (fun t => a * f t) j = a * coef f j := by
  unfold coef
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem recurrence {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    (z^(k+2)).re + (z^k).re = 2 * (z^(k+1)).re * z.re := by
  have he : z^(k+1) * conj z = z^k := by
    rw [pow_succ,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  have e := congrArg Complex.re he
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im] at e
  rw [pow_succ,Complex.mul_re]
  linarith

theorem step {f : ℝ → ℂ} (hf : Continuous f) (hu : ∀ t, ‖f t‖ = 1) (k p j : ℕ) :
    coef (product f (k+2) p) j + coef (product f k p) j =
      2 * coef (product f (k+1) (p+1)) j := by
  rw [← coef_add (product_cont hf _ _) (product_cont hf _ _),← coef_const]
  congr 1
  funext t
  unfold product wave
  rw [← add_mul,recurrence (hu t),pow_succ]
  ring

theorem transfer {f g : ℝ → ℂ} (hf : Continuous f) (hu : ∀ t, ‖f t‖ = 1)
    (hg : Continuous g) (hv : ∀ t, ‖g t‖ = 1) {j l : ℕ} {a : ℝ}
    (h : ∀ k, coef (wave f k) j = a * coef (wave g k) l) (p k : ℕ) :
    coef (product f k p) j = a * coef (product g k p) l := by
  induction p generalizing k with
  | zero => unfold product; simpa using h k
  | succ p ih =>
    cases k with
    | zero =>
      have he (v : ℝ → ℂ) : product v 0 (p+1) = product v 1 p := by
        ext t
        simp [product,wave,pow_succ,mul_comm]
      rw [he,he,ih]
    | succ k =>
      linear_combination
        -(1/2) * step hf hu k p j + a/2 * step hg hv k p l +
        (1/2) * ih (k+2) + (1/2) * ih k

theorem poly_transfer {f g : ℝ → ℂ} (hf : Continuous f) (hu : ∀ t, ‖f t‖ = 1)
    (hg : Continuous g) (hv : ∀ t, ‖g t‖ = 1) {j l : ℕ} {a : ℝ}
    (h : ∀ k, coef (wave f k) j = a * coef (wave g k) l) (p : Polynomial ℝ) :
    coef (fun t => p.eval (f t).re) j = a * coef (fun t => p.eval (g t).re) l := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hc {v : ℝ → ℂ} (hv : Continuous v) (r : Polynomial ℝ) :
        Continuous (fun t => r.eval (v t).re) :=
      r.continuous.comp (Complex.continuous_re.comp hv)
    simp_rw [Polynomial.eval_add]
    rw [coef_add (hc hf _) (hc hf _),coef_add (hc hg _) (hc hg _),hp,hq,mul_add]
  | monomial n c =>
    simp_rw [Polynomial.eval_monomial]
    rw [coef_const,coef_const,mul_left_comm a]
    have he := transfer hf hu hg hv h n 0
    unfold product at he
    simp [wave] at he
    rw [he]

end CircleGate
