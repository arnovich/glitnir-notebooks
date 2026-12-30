import PeriodicFlow.FanRate
import PeriodicFlow.TriadComparable
import PeriodicFlow.TriadDirection

/-! Geometry of selected outputs from a common source. Short steps have a
bounded total squared radial gap. Longer steps incur an efficiency loss. -/
namespace PeriodicFlow
open Finset

private theorem fan_radial_gap (k q : RefGrid) :
    |frequency k - frequency q| ≤ frequency (k-q) := by
  have vec : refVector (k-q) = refVector k - refVector q := by ext; simp [refVector]
  unfold frequency
  rw [vec]
  exact abs_norm_sub_norm_le _ _

/-- The selected steps from q fit inside the ball of the longest
nonzero step. Its lattice count costs three powers and each weight two. -/
theorem fan_ball {η : ℝ} (he : 0 ≤ η) (S : Finset RefGrid) (A : RefGrid → RefGrid → Prop)
    (small : ∀ k q, A k q → frequency (k-q)^5 ≤ η * frequency q ^ 4) (q : RefGrid) :
    (∑ k ∈ S, fanWeight A k q) ≤ (27*η) * frequency q ^ 4 := by
  classical
  let T := S.filter fun k => A k q ∧ k ≠ q
  have off (k : RefGrid) (hk : k ∈ S) (out : k ∉ T) : fanWeight A k q = 0 := by
    by_cases keep : A k q
    · have eq : k = q := Classical.byContradiction fun h => out (mem_filter.mpr ⟨hk,keep,h⟩)
      simp [fanWeight,eq,min_eq_left (frequency_nonneg q)]
    simp [fanWeight,keep]
  rw [← sum_subset (show T ⊆ S from filter_subset _ _) off]
  rcases T.eq_empty_or_nonempty with empty | active
  · rw [empty,sum_empty]
    positivity
  obtain ⟨m,hm,top⟩ := exists_max_image T (fun k => frequency (k-q)) active
  obtain ⟨_,keep,ne⟩ := mem_filter.mp hm
  let D := frequency (m-q)
  have one : 1 ≤ D := lattice_gap _ (sub_ne_zero.mpr ne)
  have card : (T.card : ℝ) ≤ 27*D^3 := by
    let B := T.image (Equiv.subRight q)
    refine le_trans ?_ (annulus_inner_card one B)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (Equiv.subRight q) _ (Equiv.subRight q).injective.injOn
    intro k hk
    exact mem_filter.mpr ⟨mem_image_of_mem _ hk,top k hk⟩
  refine (sum_le_card_nsmul T (fun k => fanWeight A k q) (D^2) ?_).trans ?_
  · intro k hk
    rw [fanWeight,ite_eq_left (mem_filter.mp hk).2.1,← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    obtain ⟨lo,hi⟩ := abs_le.mp ((fan_radial_gap k q).trans (top k hk))
    exact abs_le.mpr ⟨le_min lo ((neg_nonpos.mpr (frequency_nonneg _)).trans
      (frequency_nonneg q)),(min_le_left _ _).trans hi⟩
  rw [nsmul_eq_mul]
  calc
    _ ≤ (27*D^3)*D^2 := mul_le_mul_of_nonneg_right card (sq_nonneg _)
    _ = 27*D^5 := by ring
    _ ≤ 27*(η * frequency q ^ 4) :=
      mul_le_mul_of_nonneg_left (small m q keep) (by norm_num)
    _ = _ := by ring

private theorem fan_step (rule : TriadComparableRule) {V : Spectrum} (phys : PhysicalData V)
    (K : ℝ) (k q : RefGrid) (near : 63/64 < triadEfficiency K V k q) :
    frequency (k-q)^2 ≤ 64 * (1 - triadEfficiency K V k q) * frequency q ^ 2 := by
  let x := frequency k
  let y := frequency q
  let d := frequency (k-q)
  let e := triadEfficiency K V k q
  have hy : 0 ≤ y := frequency_nonneg q
  have loss (δ : ℝ) (hp : 0 ≤ δ) (one : δ ≤ 1) (comp : δ*(x*y) ≤ d^2) :
      δ ≤ 32 * (1-e) := by
    rcases (triad_denominator_nonneg V k q).eq_or_lt with zero | pos
    · rw [triadEfficiency,← zero,div_zero] at near
      norm_num at near
    have le : e ≤ 1-δ/32 :=
      (div_le_iff₀ pos).mpr (triad_comparable_bound rule phys K k q hp one comp)
    linarith only [le]
  have short : d^2 < 1/2*(x*y) := by
    by_contra! h
    change 63/64 < e at near
    linarith only [near,loss _ (by norm_num) (by norm_num) h]
  have width : (x-y)^2 ≤ d^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (fan_radial_gap k q) 2
  have close : x ≤ 2*y := by
    by_contra! h
    linarith only [short,width,mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ 2*x-y by linarith only [h,hy])]
  have pos : 0 < x*y := by linarith only [short,sq_nonneg d]
  have gap := loss (d^2/(x*y)) (by positivity)
    ((div_le_iff₀ pos).mpr (by linarith only [short,pos]))
    (div_mul_cancel₀ _ pos.ne').le
  have nn : 0 ≤ 32 * (1-e) := (div_nonneg (sq_nonneg _) pos.le).trans gap
  refine ((div_le_iff₀ pos).mp gap).trans ?_
  change 32 * (1-e) * (x*y) ≤ 64 * (1-e) * y^2
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right close hy) nn]

/-- At efficiency above 63/64, steps outside the small ball force a
strict lower bound on the deficit at the scale of the source. -/
theorem fan_efficiency (rule : TriadComparableRule) {V : Spectrum} (phys : PhysicalData V)
    (K : ℝ) (k q : RefGrid) {η : ℝ} (he : 0 ≤ η)
    (big : η * frequency q ^ 4 < frequency (k-q)^5)
    (near : 63/64 < triadEfficiency K V k q) :
    η^2 < (64 * (1 - triadEfficiency K V k q))^5 * frequency q ^ 2 := by
  have bound := pow_le_pow_left₀ (sq_nonneg _) (fan_step rule phys K k q near) 5
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ frequency q ^ 8 by positivity)
  calc
    _ = (η * frequency q ^ 4)^2 := by ring
    _ < (frequency (k-q)^5)^2 := pow_lt_pow_left₀ big (by positivity) (by decide)
    _ = (frequency (k-q)^2)^5 := by ring
    _ ≤ _ := bound
    _ = _ := by ring

end PeriodicFlow
