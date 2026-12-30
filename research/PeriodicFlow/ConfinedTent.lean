import PeriodicFlow.FullEnergy
import PeriodicFlow.WalkEstimates

/-! A tent on a finite band is a subeigenfunction of nearest-neighbor
averaging. Its central defect tends to zero as the band widens. -/
noncomputable section
namespace PeriodicFlow
open Real

def confinedTent (L : ℕ) (k : ℤ) := (L:ℝ) + 1 - |(k:ℝ)|

variable {L : ℕ} {σ : ℝ} {a t : ℝ}

theorem confined_abs {k : ℤ} (hk : k ∈ bandKeys L) : |(k:ℝ)| ≤ L := by
  rw [bandKeys, Finset.mem_Icc] at hk
  exact abs_le.mpr ⟨by exact_mod_cast hk.1,by exact_mod_cast hk.2⟩

theorem confined_pos {k : ℤ} (hk : k ∈ bandKeys L) : 0 < confinedTent L k := by
  unfold confinedTent
  linarith only [confined_abs hk]

theorem confined_center (L : ℕ) : (0:ℤ) ∈ bandKeys L := by
  rw [bandKeys,Finset.mem_Icc]
  omega

private theorem confined_sub (wide : σ*((L:ℝ)+1) ≤ L)
    (hlt : σ < 1) {k : ℤ} (hk : k ∈ bandKeys L) :
    2*σ*confinedTent L k ≤ confinedTent L (k-1) + confinedTent L (k+1) := by
  have cmp := mul_le_mul_of_nonneg_right hlt.le (confined_pos hk).le
  unfold confinedTent at *
  push_cast
  rcases lt_trichotomy k 0 with h|rfl|h
  · have le : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [abs_of_nonpos (show (k:ℝ)-1 ≤ 0 by linarith),
      abs_of_nonpos (show (k:ℝ)+1 ≤ 0 by linarith)]
    rw [abs_of_nonpos (show (k:ℝ) ≤ 0 by linarith)] at cmp ⊢
    linarith only [cmp]
  · norm_num
    linarith only [wide]
  · have le : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [abs_of_nonneg (show (k:ℝ)-1 ≥ 0 by linarith),
      abs_of_nonneg (show (k:ℝ)+1 ≥ 0 by linarith)]
    rw [abs_of_nonneg (show (k:ℝ) ≥ 0 by linarith)] at cmp ⊢
    linarith only [cmp]

/-- Edges leading outside the band have zero test weight there. -/
private theorem confined_shift (L : ℕ) (d : ℤ) (hd : -1 ≤ d) (hd' : d ≤ 1)
    (f : ℤ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ bandKeys L, confinedTent L (k-d)*f k ≤
      ∑ k ∈ bandKeys L, confinedTent L k*f (k+d) := by
  let S := (bandKeys L).filter fun k => k+d ∈ bandKeys L
  have eq : ∑ k ∈ bandKeys L, confinedTent L (k-d)*f k =
      ∑ k ∈ S, confinedTent L k*f (k+d) := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => k-d) ?_ ?_ ?_ ?_
    · intro k hk ne
      refine Finset.mem_filter.mpr ⟨?_,by rwa [sub_add_cancel]⟩
      rw [bandKeys,Finset.mem_Icc] at hk ⊢
      by_contra outside
      have edge : k-d = (L:ℤ)+1 ∨ k-d = -((L:ℤ)+1) := by omega
      apply left_ne_zero_of_mul ne
      have hz : confinedTent L ((L:ℤ)+1) = 0 := by
        simp [confinedTent,abs_of_nonneg (show 0 ≤ (L:ℝ)+1 by positivity)]
      rcases edge with edge|edge
      · rw [edge,hz]
      rw [edge,confinedTent,Int.cast_neg,abs_neg]
      exact hz
    · intro i _ _ j _ _ e
      omega
    · intro j hj ne
      refine ⟨j+d,(Finset.mem_filter.mp hj).2,?_,add_sub_cancel_right j d⟩
      rwa [add_sub_cancel_right]
    intro k _ _
    rw [sub_add_cancel]
  rw [eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k hk _ => mul_nonneg (confined_pos hk).le (hf _))

def confinedSum (L : ℕ) (a : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ bandKeys L, confinedTent L k * walk a n k t

theorem confined_step (ha : 0 ≤ a) (n : ℕ) (ht : 0 ≤ t)
    (wide : σ*((L:ℝ)+1) ≤ L) (hlt : σ < 1) :
    a*σ*exp (-t) * confinedSum L a n t ≤
      ∑ k ∈ bandKeys L, confinedTent L k * walkStep a (walk a n) k t := by
  let f := fun k => walk a n k t
  have hf (k : ℤ) : 0 ≤ f k := walk_nonneg ha n k ht
  have both : 2*σ*confinedSum L a n t ≤
      ∑ k ∈ bandKeys L, confinedTent L k * (f (k+1)+f (k-1)) := by
    have right := confined_shift L 1 (by decide) (by decide) f hf
    have left := confined_shift L (-1) (by decide) (by decide) f hf
    simp only [sub_neg_eq_add,← sub_eq_add_neg] at left
    unfold confinedSum
    simp only [mul_add,Finset.sum_add_distrib]
    apply le_trans _ (add_le_add right left)
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (confined_sub wide hlt hk) (hf k)
  apply le_trans (b := a/2 * exp (-t) * (2*σ*confinedSum L a n t))
  · exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left both (by positivity : 0 ≤ a/2 * exp (-t))).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

end PeriodicFlow
