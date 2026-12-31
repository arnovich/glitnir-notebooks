import FullOrbit.Sound

/-! Each bit tested by the final mask corresponds to a single
multidegree. Group equal indices before testing the sign. -/
namespace FullOrbit.Pack
open Finset

def valid (G : Grid) (p : Code) :=
  G.shape == p.d && decide (p.bound < 2^G.k) && check G.k G.shape.size p.value

theorem Sound.positive {G : Grid} {t : Point} {p : Code} {x : ℝ}
    (h : Sound G t p x) (ok : valid G p = true) : 0 < x := by
  classical
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨d,hb⟩,hp⟩ := ok
  obtain ⟨I,_,a,c,ha,hc,he,hv⟩ := h
  rw [← d] at ha hv
  let f (i : I) := G.shape.index (a i)
  let S (j : ℕ) := univ.filter (fun i => f i = j)
  let C (j : ℕ) := ∑ i ∈ S j, c i
  have hm : ∀ i ∈ univ, f i ∈ range G.shape.size :=
    fun i _ => mem_range.mpr (Dim.lt (ha i))
  have b (j : ℕ) (_ : j < G.shape.size) : |C j| < (2:ℤ)^G.k := by
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    have s : S j ⊆ univ := subset_univ _
    have u := sum_le_sum_of_subset_of_nonneg s (fun i _ _ => abs_nonneg (c i))
    exact (u.trans hc).trans_lt (by exact_mod_cast hb)
  have e : (∑ j ∈ range G.shape.size, C j * (base G.k : ℤ)^j) = p.value := by
    rw [← he,← sum_fiberwise_of_maps_to hm]
    apply sum_congr rfl
    intro j _
    unfold C S
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have hij := (mem_filter.mp hi).2
    rw [← hij]
    rfl
  rw [← e] at hp
  have pos := check_positive C b hp
  have slice (j : ℕ) (u : Dim) (hu : u ≤ G.shape) (hj : G.shape.index u = j) :
      (∑ i ∈ S j, (c i : ℝ)*t.val G.shape (a i)) = (C j : ℝ)*t.val G.shape u := by
    rw [show (C j : ℝ) = ∑ i ∈ S j, (c i : ℝ) by simp [C],sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [Dim.inj (ha i) hu (((mem_filter.mp hi).2 : f i = j).trans hj.symm)]
  rw [← hv,← sum_fiberwise_of_maps_to hm]
  apply sum_pos'
  · intro j hj
    by_cases h : (S j).Nonempty
    · obtain ⟨i,hi⟩ := h
      rw [slice _ _ (ha i) (mem_filter.mp hi).2]
      exact mul_nonneg (by exact_mod_cast (pos j (mem_range.mp hj)).le) (t.nn _ _)
    change 0 ≤ ∑ i ∈ S j, _
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  obtain ⟨u,hu,hu'⟩ := t.positive G.shape
  refine ⟨G.shape.index u,mem_range.mpr (Dim.lt hu),?_⟩
  rw [slice _ _ hu rfl]
  exact mul_pos (by exact_mod_cast pos _ (Dim.lt hu)) hu'

end FullOrbit.Pack
