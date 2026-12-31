import FullOrbit.Filter

/-! Polynomial upper bounds on the clock deficit from Jensen's inequality. -/

noncomputable section
namespace FullOrbit.Reflect
open Real

variable {d : ℝ}

private lemma substitute (hd : 0 ≤ d) : 2*π*√(d/(2*π))^2 = d := by
  rw [sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]

lemma uniform_budget (hd : 0 ≤ d) : d*(1-√(d/(2*π))) ≤ 0.94 := by
  let x := √(d/(2*π))
  have p := pi_pos
  have hn : 0 ≤ x := sqrt_nonneg _
  have sub : 2*π*x^2 = d := substitute hd
  change d*(1-x) ≤ _
  rw [← sub]
  have h := mul_nonneg (show 0 ≤ π*(x+1/3) by positivity) (sq_nonneg (x-2/3))
  linarith only [h,pi_lt_d2]

lemma late_budget (hd : 3.6 ≤ d) (hp : d ≤ 2*π) :
    d*(1-√(d/(2*π))) ≤ (6.284-d)*(1/2-0.059*(6.284-d)) := by
  let x := √(d/(2*π))
  have hn : 0 ≤ x := sqrt_nonneg _
  have hx : x ≤ 1 := by
    have sub : x^2 ≤ 1 := by
      unfold x
      rw [sq_sqrt (div_nonneg (by linarith) (by positivity))]
      exact (div_le_one (by positivity)).mpr hp
    nlinarith
  have law : 2*π*x^2 = d := substitute (by linarith)
  have hh : 0 ≤ (1+2*x)-0.236*π*(1+x)^2 := by
    have v := mul_nonneg (sq_nonneg (1+x)) (show 0 ≤ 3/4-0.236*π by linarith [pi_lt_d2])
    nlinarith only [v,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1+3*x by positivity)]
  have he := mul_nonneg (show 0 ≤ π*(1-x)^2 by positivity) hh
  have hpi : 2*π ≤ 6.284 := by linarith [pi_lt_d4]
  change d*(1-x) ≤ _
  apply le_trans (b := (2*π-d)*(1/2-0.059*(2*π-d)))
  · rw [← law]
    linarith only [he]
  have hm := mul_nonneg (sub_nonneg.mpr hpi)
    (show 0 ≤ 1/2-0.059*(6.284-d+(2*π-d)) by linarith)
  linarith only [hm]

end FullOrbit.Reflect
