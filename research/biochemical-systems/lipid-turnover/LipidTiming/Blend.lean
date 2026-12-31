import LipidTiming.Polynomial
import LipidTiming.Trade

/-! # Recovering two source compositions from a pair of means

Strict inequalities on finitely many coordinates, including the unmeasured
remainder, persist at some finite polynomial degree. At that degree the
two first moments give an invertible linear system.
-/

namespace LipidTiming
noncomputable section

open Filter Topology

variable {ι : Type*} [Fintype ι]

private theorem between_large {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ D : ℝ in atTop, Between (trade D D) x y := by
  have large := (eventually_gt_atTop (0 : ℝ)).and
    ((eventually_gt_atTop (2 * x / y)).and (eventually_gt_atTop (2 * y / x)))
  refine large.mono ?_
  rintro D ⟨hd, hxy, hyx⟩
  have half : D / 2 ≤ trade D D := by
    rw [trade, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨hx, hy, ?_, ?_⟩
  · linarith only [(div_lt_iff₀ hy).mp hxy, mul_le_mul_of_nonneg_right half hy.le]
  · linarith only [(div_lt_iff₀ hx).mp hyx, mul_le_mul_of_nonneg_right half hx.le]

/-- Every interior pair satisfies the joint bound for all sufficiently large
common choices of the two factors. This also allows one choice for a finite
collection of pairs. -/
theorem eventually_matched {z : Row ι} (h : Interior z) :
    ∀ᶠ D : ℝ in atTop, Matched (trade D D) z := by
  apply Eventually.and
  · exact eventually_all.mpr fun i => between_large (h.1.1 i) (h.2.1 i)
  · exact between_large (sub_pos.mpr h.1.2) (sub_pos.mpr h.2.2)

theorem any_bound {z : Row ι} (h : Interior z) :
    ∃ D : ℝ, 1 < D ∧ Matched (trade D D) z :=
  ((eventually_gt_atTop (1 : ℝ)).and (eventually_matched h)).exists

private theorem finite_degree {D H : ℝ} {z : Row ι} (hd : 1 < D) (hh : 1 < H)
    (hz : Matched (trade D H) z) :
    ∃ n : ℕ, 0 < n ∧ Matched (trade (reach D n) H) z := by
  have limit : Tendsto (fun n => trade (reach D n) H) atTop (𝓝 (trade D H)) :=
    (((tendsto_reach hd).mul tendsto_const_nhds).add tendsto_const_nhds).div
      ((tendsto_reach hd).add tendsto_const_nhds) (show D + H ≠ 0 by linarith)
  have keep {x y : ℝ} (p : Between (trade D H) x y) :
      ∀ᶠ n in atTop, Between (trade (reach D n) H) x y := by
    obtain ⟨hx, hy, hxy, hyx⟩ := p
    have a := (limit.mul tendsto_const_nhds).eventually_const_lt hxy
    have b := (limit.mul tendsto_const_nhds).eventually_const_lt hyx
    exact (a.and b).mono fun _ hab => ⟨hx, hy, hab⟩
  have all : ∀ᶠ n in atTop, Matched (trade (reach D n) H) z := by
    apply Eventually.and
    · exact eventually_all.mpr fun i => keep (hz.1 i)
    · exact keep hz.2
  exact ((eventually_gt_atTop (0 : ℕ)).and all).exists

private def source (R x y : ℝ) : ℝ := (R * x - y) / (R - 1)

private theorem source_positive {R H x y : ℝ} (hr : 1 < R) (hh : 1 < H)
    (p : Between (trade R H) x y) : 0 < source R x y := by
  have smaller : trade R H < R := by
    rw [trade, div_lt_iff₀ (by linarith)]
    nlinarith
  exact div_pos (sub_pos.mpr (p.2.2.2.trans (mul_lt_mul_of_pos_right smaller p.1)))
    (sub_pos.mpr hr)

private theorem source_inside {R H : ℝ} {x y : ι → ℝ} (hr : 1 < R) (hh : 1 < H)
    (hp : ∀ i, Between (trade R H) (x i) (y i))
    (rest : Between (trade R H) (1 - ∑ i, x i) (1 - ∑ i, y i)) :
    Inside (fun i => source R (x i) (y i)) := by
  refine ⟨fun i => source_positive hr hh (hp i), ?_⟩
  have gap := source_positive hr hh rest
  unfold source at gap ⊢
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← div_eq_mul_inv, div_lt_iff₀ (sub_pos.mpr hr)]
  rw [lt_div_iff₀ (sub_pos.mpr hr)] at gap
  linarith only [gap]

private theorem source_le {R H x y : ℝ} (hr : 1 < R) (hh : 1 < H)
    (p : x < trade R H * y) : source R x y ≤ H * source R y x := by
  rw [trade, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)] at p
  unfold source
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (sub_pos.mpr hr)]
  linarith only [p]

private theorem recover {R : ℝ} (hr : 1 < R) (x y : ℝ) :
    x = (R * source R x y + source R y x) / (R + 1) := by
  have hp : 0 < R + 1 := by linarith
  have hm := sub_pos.mpr hr
  unfold source
  field_simp
  ring

/-- Two interior source endpoints realize the desired means, with every
displayed coordinate respecting the prescribed range factor. -/
theorem blend {D H : ℝ} {z : Row ι} (hd : 1 < D) (hh : 1 < H)
    (match' : Matched (trade D H) z) :
    ∃ (n : ℕ) (u v : ι → ℝ), 0 < n ∧ Inside u ∧ Inside v ∧
      (∀ i, u i ≤ H * v i ∧ v i ≤ H * u i) ∧
      ∀ i, z.pe i = (reach D n * u i + v i) / (reach D n + 1) ∧
        z.pg i = (u i + reach D n * v i) / (reach D n + 1) := by
  obtain ⟨n, hn, hp, rest⟩ := finite_degree hd hh match'
  have hr := reach_pos hd hn
  have flip {x y : ℝ} (p : Between (trade (reach D n) H) x y) :
      Between (trade (reach D n) H) y x := ⟨p.2.1, p.1, p.2.2.2, p.2.2.1⟩
  refine ⟨n, fun i => source (reach D n) (z.pe i) (z.pg i),
    fun i => source (reach D n) (z.pg i) (z.pe i), hn, source_inside hr hh hp rest,
    source_inside hr hh (fun i => flip (hp i)) (flip rest), ?_, ?_⟩
  · exact fun i => ⟨source_le hr hh (hp i).2.2.1, source_le hr hh (hp i).2.2.2⟩
  · intro i
    refine ⟨recover hr _ _, ?_⟩
    rw [add_comm (source ..)]
    exact recover hr _ _

end
end LipidTiming
