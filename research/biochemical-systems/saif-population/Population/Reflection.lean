import Population.Interpolation

/-! # Opposite probability laws with equal low-order moments

The dominant mass is on the positive side in the first law.
Reflection gives the second law. Even moments are unchanged. The
odd moments below degree 2n+1 are all zero in both laws.
-/

namespace Population
open Set
noncomputable section

namespace OddMoments
variable {n : ℕ} {R ε : ℝ}

structure Points (n : ℕ) (R ε : ℝ) where
  z : Fin (n+1) → ℝ
  w : Fin (n+1) → ℝ
  away : ∀ i, |z i| ∈ Ioc (0 : ℝ) R
  side : 0 < z 0
  pos : ∀ i, 0 < w i
  unit : ∑ i, w i = 1
  large : 1-ε < 2 * w 0 - 1
  vanish : ∀ j < n, ∑ i, w i * (z i)^(2*j+1) = 0

/-- Choose the central atom after fixing the other n radii. -/
theorem points_exist (n : ℕ) (hr : 0 < R) (ep : 0 < ε) :
    Nonempty (Points n R ε) := by
  obtain ⟨x, ⟨xp, xr⟩, nz, tiny⟩ := small_tail n hr ep
  let z : Fin (n+1) → ℝ :=
    Fin.cons x (fun i => orient (correction R i x) (radius R i))
  let v : Fin (n+1) → ℝ := Fin.cons 1 (fun i => |correction R i x|)
  let A := ∑ i : Fin n, |correction R i x|
  have nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have total : ∑ i, v i = 1 + A := by
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ, A]
  have pos : 0 < 1+A := by linarith only [nn]
  refine ⟨z, (fun i => v i/(1+A)), ?_, xp, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · change |x| ∈ _
      rwa [abs_of_pos xp, mem_Ioc, and_iff_right xp]
    · simp only [z, Fin.cons_succ, abs_orient _ (range hr u).1.le]
      exact range hr u
  · intro i
    apply div_pos _ pos
    refine Fin.cases ?_ (fun u => ?_) i
    · exact one_pos
    · simp only [v, Fin.cons_succ]
      exact abs_pos.mpr (nz u)
  · rw [← Finset.sum_div, total, div_self pos.ne']
  · change 1-ε < 2*(1/(1+A))-1
    change A < ε/2 at tiny
    rw [lt_sub_iff_add_lt, ← mul_div_assoc, lt_div_iff₀ pos]
    linarith only [tiny, mul_nonneg ep.le nn]
  intro j hj
  have move (i : Fin (n+1)) :
      v i/(1+A) * (z i)^(2*j+1) = v i * (z i)^(2*j+1) / (1+A) := by ring
  rw [Finset.sum_congr rfl (fun i _ => move i), ← Finset.sum_div, Fin.sum_univ_succ]
  simp only [v, z, Fin.cons_zero, Fin.cons_succ, one_mul, cancel hr x j hj, zero_div]

namespace Points
variable (u : Points n R ε)
include u

theorem reflected (j : ℕ) (hj : j ≤ 2*n) :
    ∑ i, u.w i * (u.z i)^j = ∑ i, u.w i * (-u.z i)^j := by
  obtain ⟨m, even | odd⟩ := Nat.even_or_odd' j
  · simp only [even, pow_mul, neg_sq]
  have van := u.vanish m (by omega)
  have neg (x w : ℝ) : w * (-x)^(2*m+1) = -(w * x^(2*m+1)) := by
    rw [pow_succ (-x) (2*m), pow_mul (-x) 2 m, neg_sq, pow_succ x (2*m), pow_mul x 2 m]
    ring
  rw [odd]
  simp only [neg, Finset.sum_neg_distrib, van, neg_zero]

/-- Dominant opposite classifications force a large difference,
regardless of the remaining n contributions. -/
theorem difference (f g : Fin (n+1) → ℝ)
    (fp : ∀ i, 0 ≤ f i) (gu : ∀ i, g i ≤ 1) (f0 : f 0 = 1) (g0 : g 0 = 0) :
    1-ε < (∑ i, u.w i * f i) - ∑ i, u.w i * g i := by
  have hi := Finset.single_le_sum (f := fun i => u.w i * f i)
    (fun i _ => mul_nonneg (u.pos i).le (fp i)) (Finset.mem_univ 0)
  have lo := Finset.single_le_sum (f := fun i => u.w i - u.w i * g i)
    (fun i _ => sub_nonneg.mpr (mul_le_of_le_one_right (u.pos i).le (gu i)))
    (Finset.mem_univ 0)
  rw [f0, mul_one] at hi
  rw [g0, mul_zero, sub_zero, Finset.sum_sub_distrib, u.unit] at lo
  linarith only [u.large, hi, lo]

end Points
end OddMoments
end
end Population
