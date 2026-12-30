import PeriodicFlow.TriadComparable
import PeriodicFlow.TriadDirection

/-! Any path doubling its radius in L transfers must pay a total
efficiency deficit. No monotonicity of the radii, common time or
common taper is required. -/
namespace PeriodicFlow
open Finset

theorem triad_step_loss (rule : TriadComparableRule) {v : Spectrum} (phys : PhysicalData v)
    (K : ℝ) (k q : RefGrid) {M : ℝ} (pos : 0 < M) (hx : frequency k ≤ M)
    (hy : frequency q ≤ M) :
    (frequency k - frequency q)^2 ≤ 32*M^2*(1-triadEfficiency K v k q) := by
  let δ := (frequency k - frequency q)^2 / M^2
  have x := frequency_nonneg k
  have y := frequency_nonneg q
  have hp : 0 ≤ δ := by unfold δ; positivity
  have eq : δ*M^2 = (frequency k - frequency q)^2 := div_mul_cancel₀ _ (by positivity)
  have low : δ ≤ 1 := by
    refine (div_le_iff₀ (by positivity : 0 < M^2)).mpr ?_
    rw [one_mul,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2
  have comp : δ*(frequency k * frequency q) ≤ frequency (k-q)^2 := by
    have pair : frequency k * frequency q ≤ M^2 := by
      rw [sq]; exact mul_le_mul hx hy y pos.le
    refine (mul_le_mul_of_nonneg_left pair hp).trans ?_
    rw [eq,← sq_abs]
    have vec : refVector (k-q) = refVector k - refVector q := by ext; simp [refVector]
    unfold frequency
    rw [vec]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have gap : triadEfficiency K v k q ≤ 1-δ/32 := by
    unfold triadEfficiency
    rcases (triad_denominator_nonneg v k q).eq_or_lt with zero | big
    · rw [← zero,div_zero]
      linarith only [low]
    exact (div_le_iff₀ big).mpr (triad_comparable_bound rule phys K k q hp low comp)
  linarith only [eq,mul_le_mul_of_nonneg_left gap (sq_nonneg M)]

variable {v : ℕ → Spectrum} (phys : ∀ i, PhysicalData (v i))
    (K : ℕ → ℝ) (q : ℕ → RefGrid) {L : ℕ} (len : 0 < L)
    (start : 0 < frequency (q 0)) (cross : 2*frequency (q 0) ≤ frequency (q L))
include phys len start cross

theorem triad_octave_cost (rule : TriadComparableRule) :
    1/(128*(L:ℝ)) ≤ ∑ i ∈ range L, (1-triadEfficiency (K i) (v i) (q (i+1)) (q i)) := by
  let f := fun i => frequency (q i)
  let d := fun i => f (i+1) - f i
  let e := fun i => 1-triadEfficiency (K i) (v i) (q (i+1)) (q i)
  obtain ⟨m,mem,top⟩ := exists_max_image (range (L+1)) f ⟨0,mem_range.mpr (by omega)⟩
  have last : f L ≤ f m := top L (mem_range.mpr (by omega))
  change 2*f 0 ≤ f L at cross
  change 0 < f 0 at start
  have pos : 0 < f m := by linarith only [last,start,cross]
  have low : f m/2 ≤ ∑ i ∈ range L, |d i| := by
    have sub : range m ⊆ range L := range_subset_range.mpr
      (Nat.le_of_lt_succ (mem_range.mp mem))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f := fun i => |d i|)
      (fun i _ _ => abs_nonneg _))
    refine le_trans ?_ (sum_le_sum fun i _ => le_abs_self (d i))
    unfold d
    rw [sum_range_sub]
    linarith only [last,cross]
  have cs := sum_mul_sq_le_sq_mul_sq (range L) (fun _ => (1:ℝ)) (fun i => |d i|)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sq_abs] at cs
  have up : (∑ i ∈ range L, d i ^ 2) ≤ 32*(f m)^2 * ∑ i ∈ range L, e i := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    have lt := mem_range.mp hi
    exact triad_step_loss rule (phys i) (K i) (q (i+1)) (q i) pos
      (top _ (mem_range.mpr (by omega))) (top _ (mem_range.mpr (by omega)))
  have cmp := ((pow_le_pow_left₀ (by positivity) low 2).trans cs).trans
    (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg L))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 128*L)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  change f m^2 * 1 ≤ f m^2 * ((∑ i ∈ range L, e i) * (128*L))
  linarith only [cmp]

theorem triad_octave_gap (rule : TriadComparableRule) :
    ∃ i < L, triadEfficiency (K i) (v i) (q (i+1)) (q i) ≤ 1 - 1/(128*(L:ℝ)^2) := by
  by_contra! h
  have upper := sum_lt_sum_of_nonempty (s := range L) ⟨0,mem_range.mpr len⟩
    (f := fun i => 1-triadEfficiency (K i) (v i) (q (i+1)) (q i))
    (g := fun _ => 1/(128*(L:ℝ)^2))
    (fun i mem => by linarith only [h i (mem_range.mp mem)])
  rw [sum_const,card_range,nsmul_eq_mul] at upper
  have eq : (L:ℝ)*(1/(128*(L:ℝ)^2)) = 1/(128*L) := by field_simp
  rw [eq] at upper
  exact upper.not_ge (triad_octave_cost phys K q len start cross rule)

omit len cross in
theorem triad_neighbour_gap (rule : TriadComparableRule) (ends : 2*frequency (q 0) ≤ frequency (q 2)) :
    triadEfficiency (K 0) (v 0) (q 1) (q 0) ≤ 511/512 ∨
    triadEfficiency (K 1) (v 1) (q 2) (q 1) ≤ 511/512 := by
  obtain ⟨i,hi,low⟩ := triad_octave_gap phys K q (by decide : 0 < 2) start ends rule
  interval_cases i
  · left; norm_num at low; linarith only [low]
  · right; norm_num at low; linarith only [low]

end PeriodicFlow
