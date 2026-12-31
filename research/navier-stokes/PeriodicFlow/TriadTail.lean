import PeriodicFlow.AnnulusPair
import PeriodicFlow.TriadPacking

/-! A finite input cutoff suffices up to an error paid for by
dissipation. For output k and retained input q of length at most H,
the remaining input k-q has length at most 2H. -/
noncomputable section
namespace PeriodicFlow
open Set

def triadWeight (K : ℝ) := ∑ k ∈ (log_finite K).toFinset, frequency k

theorem triad_weight_nonneg (K : ℝ) : 0 ≤ triadWeight K :=
  Finset.sum_nonneg fun k _ => frequency_nonneg k

private theorem grid_subset {K H : ℝ} (kh : K ≤ H) :
    (log_finite K).toFinset ⊆ (log_finite H).toFinset := by
  intro k hk
  exact (log_finite H).mem_toFinset.mpr
    ((show frequency k ≤ K from (log_finite K).mem_toFinset.mp hk).trans kh)

private theorem input_cauchy {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (k : RefGrid) :
    let v := velocity frequency (u t)
    (∑ q ∈ (log_finite ((2:ℝ)^n)).toFinset, ‖v (k-q)‖ * (frequency q * ‖v q‖))^2 ≤
      mass Z^2 * viscRate (2^n) u t := by
  let S := (log_finite ((2:ℝ)^n)).toFinset
  let v := velocity frequency (u t)
  have off (p : RefGrid) (hp : p ∉ S) : v p = 0 := by
    have above : (2:ℝ)^n < frequency p :=
      lt_of_not_ge (fun h => hp ((log_finite _).mem_toFinset.mpr h))
    simp [v,velocity,cut.support t ht p above]
  have energy : (∑ q ∈ S, ‖v q‖^2) ≤ mass Z^2 :=
    (cut.decay data (by positivity) t ht).trans (visc_squares _ (by simpa using data.rapid 0))
  have shift : (∑ q ∈ S, ‖v (k-q)‖^2) ≤ mass Z^2 :=
    annulus_shift off energy (Equiv.subLeft k)
  refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun q => ‖v (k-q)‖)
    (fun q => frequency q * ‖v q‖)).trans ?_
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right shift (visc_rate_nonneg _ _ _)

theorem triad_input_square {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (k : RefGrid) :
    triadInput (2^n) (velocity frequency (u t)) k ^ 2 ≤ mass Z^2 * viscRate (2^n) u t := by
  refine le_trans (pow_le_pow_left₀ (triad_input_nonneg _ _ _) ?_ 2) (input_cauchy cut data ht k)
  refine Finset.sum_le_sum fun q _ => ?_
  have alt := (triad_altitude_le k q).trans (min_le_right _ _)
  rw [mul_comm (triadAltitude k q),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right alt (norm_nonneg _)) (norm_nonneg _)

/-- The discarded part of the input sum gains a factor of 1/H in
amplitude. The other input may be anywhere in the Galerkin ball. -/
theorem triad_input_tail {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t H : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 < H) (hn : H ≤ (2:ℝ)^n) (k : RefGrid) :
    let v := velocity frequency (u t)
    H^2 * (triadInput (2^n) v k - triadInput H v k)^2 ≤
      frequency k ^ 2 * (mass Z ^ 2 * viscRate (2^n) u t) := by
  let S := (log_finite ((2:ℝ)^n)).toFinset
  let B := S \ (log_finite H).toFinset
  let v := velocity frequency (u t)
  have point : H * (∑ q ∈ B, triadAltitude k q * ‖v (k-q)‖ * ‖v q‖) ≤
      frequency k * (∑ q ∈ S, ‖v (k-q)‖ * (frequency q * ‖v q‖)) := by
    have fk := frequency_nonneg k
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (show B ⊆ S from Finset.sdiff_subset)
        (fun q _ _ => mul_nonneg (norm_nonneg _) (mul_nonneg (frequency_nonneg q) (norm_nonneg _)))) fk)
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have fq : H ≤ frequency q := le_of_not_ge (fun h =>
      (Finset.mem_sdiff.mp hq).2 ((log_finite H).mem_toFinset.mpr h))
    have alt := (triad_altitude_le k q).trans (min_le_left _ _)
    calc
      _ ≤ frequency q * (frequency k * ‖v (k-q)‖ * ‖v q‖) := by
        have := triad_altitude_nonneg k q
        have := frequency_nonneg q
        gcongr
      _ = _ := by ring
  dsimp only
  rw [triadInput,triadInput,← Finset.sum_sdiff_eq_sub (grid_subset hn),← mul_pow]
  have nn : 0 ≤ H * (∑ q ∈ B, triadAltitude k q * ‖v (k-q)‖ * ‖v q‖) :=
    mul_nonneg hh.le (Finset.sum_nonneg fun q _ =>
      mul_nonneg (mul_nonneg (triad_altitude_nonneg _ _) (norm_nonneg _)) (norm_nonneg _))
  refine (pow_le_pow_left₀ nn point 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (input_cauchy cut data ht k) (sq_nonneg _)

private theorem weighted_square {x y h k M D : ℝ} (hh : 0 < h) (hk : 0 < k)
    (tail : h^2 * (x-y)^2 ≤ k^2 * (M^2 * D)) :
    x^2/k ≤ 2*(y^2/k) + 2*(k*M^2/h^2)*D := by
  have split : x^2 ≤ 2*(y^2 + (x-y)^2) := by
    simpa only [add_sub_cancel] using (add_sq_le (a := y) (b := x-y))
  have small := (le_div_iff₀' (by positivity : 0 < h^2)).mpr tail
  refine (div_le_div_of_nonneg_right
    (split.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl small) (by norm_num))) hk.le).trans_eq ?_
  field_simp

private theorem weighted_linear {x y h k M D : ℝ} (hh : 0 < h) (hk : 1 ≤ k)
    (full : x^2 ≤ M^2 * D) (tail : h^2 * (x-y)^2 ≤ k^2 * (M^2 * D)) :
    x^2/k ≤ y^2/k + 2*(k*M^2/h)*D := by
  have pos := zero_lt_one.trans_le hk
  have size := full.trans (le_mul_of_one_le_left ((sq_nonneg _).trans full) (one_le_pow₀ hk (n := 2)))
  have diff : h*(x^2-y^2) ≤ 2*k^2*(M^2*D) := by
    linarith only [size,tail,sq_nonneg (x-h*(x-y)),mul_nonneg hh.le (sq_nonneg (x-y))]
  rw [← sub_le_iff_le_add',← sub_div]
  field_simp
  linarith only [diff]

private theorem prefix_sum {n : ℕ} {u : ℝ → Spectrum} {t K H A M L : ℝ}
    (kh : K ≤ H) (hn : H ≤ (2:ℝ)^n) (ha : 0 ≤ A)
    (row : ∀ k : RefGrid, 0 < frequency k →
      let v := velocity frequency (u t)
      triadInput (2^n) v k ^ 2 / frequency k ≤
        A*(triadInput H v k ^ 2 / frequency k) +
          2*(frequency k * M^2 / L)*viscRate (2^n) u t) :
    triadPrefix (2^n) u K t ≤
      A*triadPrefix H u H t + 2*(triadWeight K * M^2 / L)*viscRate (2^n) u t := by
  unfold triadPrefix triadWeight
  rw [← Finset.sum_subset (grid_subset (kh.trans hn)) (fun k _ h => by
    have out : ¬ frequency k ≤ K := fun h' => h ((log_finite K).mem_toFinset.mpr h')
    simp [out])]
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (grid_subset kh) (fun k _ _ => by
        split
        · exact div_nonneg (sq_nonneg _) (frequency_nonneg _)
        · exact le_rfl))
      ha) _)
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k h => ?_
  have hK : frequency k ≤ K := (log_finite K).mem_toFinset.mp h
  by_cases pos : 0 < frequency k
  · rw [ite_eq_left ⟨pos,hK⟩,ite_eq_left ⟨pos,hK.trans kh⟩]
    exact row k pos
  simp [le_antisymm (not_lt.mp pos) (frequency_nonneg k)]

/-- All input modes in the smaller prefix have length at most 2H. The last
term accounts for the complete discarded input tail, summed over all
positive outputs through K. -/
theorem triad_prefix_tail {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t K H : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (hk : 0 < K) (kh : K ≤ H) (hn : H ≤ (2:ℝ)^n) :
    triadPrefix (2^n) u K t ≤
      2*triadPrefix H u H t + 2*(triadWeight K * mass Z^2 / H^2)*viscRate (2^n) u t := by
  have hh := hk.trans_le kh
  exact prefix_sum kh hn (by norm_num) fun k pos =>
    weighted_square hh pos (triad_input_tail cut data ht hh hn k)

/-- The retained prefix has coefficient one, with a larger discarded
term decaying as 1/H. -/
theorem triad_prefix_tail_linear {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t K H : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (hk : 0 < K) (kh : K ≤ H) (hn : H ≤ (2:ℝ)^n) :
    triadPrefix (2^n) u K t ≤
      triadPrefix H u H t + 2*(triadWeight K * mass Z^2 / H)*viscRate (2^n) u t := by
  have hh := hk.trans_le kh
  rw [← one_mul (triadPrefix H u H t)]
  refine prefix_sum kh hn zero_le_one fun k pos => ?_
  have gap := lattice_gap k (fun h => by simp [h,frequency_zero] at pos)
  simp only [one_mul]
  exact weighted_linear hh gap (triad_input_square cut data ht k)
    (triad_input_tail cut data ht hh hn k)

end PeriodicFlow
