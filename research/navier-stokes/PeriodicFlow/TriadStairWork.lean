import PeriodicFlow.TriadAggregate
import PeriodicFlow.TriadStairLaw

/-! On the unscaled field, the total shortfall in work on the selected
edges stays bounded above and away from zero as the path grows. -/
namespace PeriodicFlow
open Finset Set

private theorem compare_work (rule : TriadComparableRule) {V : Spectrum} (data : PhysicalData V)
    {k q : RefGrid} {K n : ℝ} (pos : 0 < n) (lo : n ≤ frequency q)
    (inc : frequency q < frequency k) (fit : frequency k ≤ K) (hi : K ≤ 4*n)
    (unit : frequency (k-q) = 1) (vk : ‖V k‖ = 1) (vp : ‖V (k-q)‖ = 1) (vq : ‖V q‖ = 1)
    (work : 0 < (signedWeight K k - signedWeight K q)*triExchange V k q) :
    let loss := 1 - triadEfficiency K V k q
    (triadCapacity K V k q - (signedWeight K k - signedWeight K q)*triExchange V k q) ∈
      Icc (n/2*loss) (2*n*loss) := by
  let d := triadDenominator V k q
  let w := (signedWeight K k - signedWeight K q)*triExchange V k q
  have bound : 2*|w| ≤ d := by
    simpa [d,w,triadDenominator] using
      triad_comparable_bound rule data K k q (δ := 0)
        le_rfl zero_le_one (by rw [zero_mul]; exact sq_nonneg _)
  have diff : signedWeight K k ≠ signedWeight K q := by
    rw [signed_weight_low fit,signed_weight_low (inc.le.trans fit)]
    exact inc.ne'
  have eq : d = Real.sqrt (frequency k * frequency q) := by
    simp [d,triadDenominator,unit,vk,vp,vq]
  have low : n ≤ d := by
    rw [eq,Real.le_sqrt pos.le (mul_nonneg (frequency_nonneg _) (frequency_nonneg _)),sq]
    exact mul_le_mul (lo.trans inc.le) lo pos.le (frequency_nonneg _)
  have high : d ≤ 4*n := by
    rw [eq,Real.sqrt_le_iff,sq]
    exact ⟨by positivity,mul_le_mul (fit.trans hi) (inc.le.trans (fit.trans hi))
      (frequency_nonneg _) (by positivity)⟩
  have hp := pos.trans_le low
  have good : 0 ≤ 1 - triadEfficiency K V k q :=
    sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by rw [one_mul]; exact bound))
  have id : triadCapacity K V k q - w = d/2*(1-triadEfficiency K V k q) := by
    rw [triadCapacity,ite_eq_right diff]
    change d/2-w = d/2*(1-2*|w|/d)
    rw [abs_of_pos (show 0 < w from work)]
    field_simp
  change triadCapacity K V k q - w ∈ _
  rw [id]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [low]) good,
    mul_le_mul_of_nonneg_right (by linarith only [high]) good⟩

theorem triad_stair_work (rule : TriadComparableRule) {n : ℕ} (hn : 0 < n) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    let v := triadStairData n
    (∑ j ∈ range (2*n),
      (triadCapacity K v (q (j+1)) (q j) -
        (signedWeight K (q (j+1)) - signedWeight K (q j))*triExchange v (q (j+1)) (q j))) ∈
          Icc (1/512 : ℝ) 1 := by
  obtain ⟨data,base,_,cross,forward⟩ := triad_stair_at hn
  let q := triadStairMode n
  let K := frequency (q (2*n))
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have init : frequency (q 0)^2 = 2*(n:ℝ)^2 := by
    simp [q,frequency,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,refVector,triadStairMode,
      Complex.norm_intCast,sq_abs,two_mul]
  have high : K ≤ 4*(n:ℝ) := by
    have low : frequency (q 0) ≤ 2*(n:ℝ) :=
      (sq_le_sq₀ (frequency_nonneg _) (by positivity)).mp
        (by linarith only [init,sq_nonneg (n:ℝ)])
    change K = 2*frequency (q 0) at cross
    linarith only [low,cross]
  have radius (j : ℕ) (hj : j ≤ 2*n) : (n:ℝ) ≤ frequency (q j) := by
    induction j with
    | zero => exact base
    | succ i ih => exact (ih (Nat.le_of_succ_le hj)).trans (forward i hj).2.2.1.le
  have edge (j : ℕ) (hj : j ∈ range (2*n)) :=
    let m := mem_range.mp hj
    let u := forward j m
    let a := triad_stair_units hn m
    compare_work rule data pos (radius j m.le) u.2.2.1 u.2.2.2.1 high
      u.1 a.1 a.2.1 a.2.2 u.2.2.2.2.1
  have low := sum_le_sum (fun j hj => (edge j hj).1)
  have up := sum_le_sum (fun j hj => (edge j hj).2)
  rw [← mul_sum] at low up
  obtain ⟨lower,upper⟩ := triad_stair_cost rule hn
  refine ⟨le_trans ?_ low,le_trans up ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (by positivity))
    field_simp
    norm_num
  refine le_trans (mul_le_mul_of_nonneg_left upper (by positivity)) ?_
  field_simp
  exact le_rfl

end PeriodicFlow
