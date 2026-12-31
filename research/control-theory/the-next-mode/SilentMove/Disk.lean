import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination

/-! # The low moments of a reparametrized circle

An analytic map of the form zⁿ h(z) shifts the spectrum of every positive
power by at least n places. Only h(0) contributes at exactly frequency n.
-/

noncomputable section
namespace CircleGate
open Real MeasureTheory Metric Set
open scoped ComplexConjugate

def point (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
def coef (f : ℝ → ℝ) (j : ℕ) := ∫ t in (0:ℝ)..(2*π), f t * cos (j*t)
def regular (h : ℂ → ℂ) := DifferentiableOn ℂ h (closedBall 0 1)
def wind (n : ℕ) (h : ℂ → ℂ) (z : ℂ) := z^n * h z

theorem point_norm (t : ℝ) : ‖point t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem point_cont : Continuous point := by unfold point; fun_prop

theorem along {h : ℂ → ℂ} (hh : regular h) : Continuous (fun t => h (point t)) :=
  hh.continuousOn.comp_continuous point_cont (by simp [mem_closedBall,point_norm])

theorem average {f : ℂ → ℂ} (hf : regular f) :
    (∫ t in (0:ℝ)..(2*π), (f (point t)).re) = 2*π * (f 0).re := by
  have he := (hf.diffContOnCl_ball (c := 0) (R := |(1:ℝ)|) (by simp)).circleAverage
  simp only [circleAverage,circleMap,Complex.ofReal_one,one_mul,zero_add] at he
  have hj : IntervalIntegrable (fun t => f (point t)) volume 0 (2*π) :=
    (along hf).intervalIntegrable _ _
  have hx := congrArg Complex.re he
  rw [Complex.smul_re,smul_eq_mul,intervalIntegral.integral_of_le two_pi_pos.le] at hx
  rw [intervalIntegral.integral_of_le two_pi_pos.le]
  change (∫ t in Ioc (0:ℝ) (2*π), RCLike.re (f (point t))) = _
  rw [integral_re hj.1,RCLike.re_to_complex]
  rw [← hx,mul_inv_cancel_left₀ two_pi_pos.ne']
  rfl

theorem power_re (t : ℝ) (j : ℕ) : ((point t)^j).re = cos (j*t) := by
  rw [point,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

theorem regular_wind {h : ℂ → ℂ} (hh : regular h) (n : ℕ) : regular (wind n h) :=
  (differentiableOn_id.pow n).mul hh

theorem pair_formula {j n : ℕ} (hj : j ≤ n) (h : ℂ → ℂ) (m : ℕ) (t : ℝ) :
    2 * (((wind n h (point t))^(m+1)).re * cos (j*t)) =
      (wind (n+j) h (point t) * (wind n h (point t))^m).re +
      (wind (n-j) h (point t) * (wind n h (point t))^m).re := by
  have hinv : (point t)^j * conj ((point t)^j) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,point_norm]
    simp
  have hm : wind (n-j) h (point t) * (wind n h (point t))^m =
      (wind n h (point t))^(m+1) * conj ((point t)^j) := by
    rw [pow_succ]
    conv_lhs => rw [← mul_one (wind (n-j) h (point t)),← hinv]
    unfold wind
    rw [show (point t)^n = (point t)^(n-j) * (point t)^j by rw [← pow_add,Nat.sub_add_cancel hj]]
    ring
  have hp : wind (n+j) h (point t) * (wind n h (point t))^m =
      (wind n h (point t))^(m+1) * (point t)^j := by
    rw [pow_succ]
    unfold wind
    rw [pow_add]
    ring
  rw [hm,hp,← power_re,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem shifted {j n : ℕ} (hn : 0 < n) (hj : j ≤ n) {h : ℂ → ℂ} (hh : regular h)
    (m : ℕ) :
    coef (fun t => ((wind n h (point t))^(m+1)).re) j =
      if j = n ∧ m = 0 then π * (h 0).re else 0 := by
  let f (k : ℕ) (z : ℂ) := wind k h z * (wind n h z)^m
  have hf (k : ℕ) : regular (f k) := (regular_wind hh k).mul ((regular_wind hh n).pow m)
  have hc (k : ℕ) : IntervalIntegrable (fun t => (f k (point t)).re) volume 0 (2*π) :=
    (Complex.continuous_re.comp (along (hf k))).intervalIntegrable
      (μ := volume) 0 (2*π)
  have H : 2 * coef (fun t => ((wind n h (point t))^(m+1)).re) j =
      2*π*(f (n+j) 0).re + 2*π*(f (n-j) 0).re := by
    rw [coef,← intervalIntegral.integral_const_mul,← average (hf _),← average (hf _),
      ← intervalIntegral.integral_add (hc _) (hc _)]
    exact intervalIntegral.integral_congr fun t _ => pair_formula hj h m t
  have h₀ : wind n h 0 = 0 := by simp [wind,zero_pow hn.ne']
  have hp : wind (n+j) h 0 = 0 := by simp [wind,zero_pow (show n+j ≠ 0 by omega)]
  simp only [f,h₀,hp,zero_mul,Complex.zero_re,mul_zero,zero_add] at H
  rcases hj.eq_or_lt with rfl|hlt
  · cases m with
    | zero => simp [wind] at H ⊢; linarith
    | succ m => simp at H ⊢; linarith
  · simp [wind,zero_pow (show n-j ≠ 0 by omega),hlt.ne] at H ⊢
    linarith

end CircleGate
