import PeriodicFlow.FarFlow

/-! Counting lattice points with radii in a thin one-sided annulus.
In the direction of a large coordinate, the shell has thickness at most
six times its radial thickness. The two remaining coordinates determine
the inner endpoint on that line. -/
noncomputable section
namespace PeriodicFlow

private def projected (k : RefGrid) (j : Fin 3) : Fin 2 → ℤ :=
  fun i => k (j.succAbove i)

private def sideSq (b : Fin 2 → ℤ) := ∑ i, (b i : ℝ)^2

private theorem axis_sq (k : RefGrid) (j : Fin 3) :
    frequency k ^ 2 = |(k j : ℝ)|^2 + sideSq (projected k j) := by
  rw [frequency, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ j]
  simp [refVector, sideSq, projected, Complex.norm_intCast, sq_abs]

private theorem large_axis (k : RefGrid) : ∃ j, frequency k / 2 ≤ |(k j : ℝ)| := by
  by_contra! h
  have sm (i : Fin 3) := pow_lt_pow_left₀ (h i) (abs_nonneg _) (by decide : 2 ≠ 0)
  have ss : frequency k ^ 2 = ∑ j, |(k j : ℝ)|^2 := by
    simp [frequency, EuclideanSpace.norm_sq_eq, refVector, Complex.norm_intCast, sq_abs]
  rw [Fin.sum_univ_three] at ss
  nlinarith only [ss, sm 0, sm 1, sm 2, sq_nonneg (frequency k)]

private def mainAxis (k : RefGrid) := Classical.choose (large_axis k)

private def innerEnd (r : ℝ) (b : Fin 2 → ℤ) := Real.sqrt (r^2 - sideSq b)

private theorem axis_thickness {r h : ℝ} (hh : 1 ≤ h) (hr : h ≤ r)
    {k : RefGrid} (lo : r < frequency k) (hi : frequency k ≤ r+h) :
    let j := mainAxis k
    let a := |(k j : ℝ)|
    let d := innerEnd r (projected k j)
    d ≤ a ∧ a ≤ d + 6*h := by
  intro j a d
  have pos : 0 < r := by linarith
  have e : frequency k ^ 2 = a ^ 2 + sideSq (projected k j) := axis_sq k j
  have low : d ≤ a := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨abs_nonneg _,by linarith only [e,pow_le_pow_left₀ pos.le lo.le 2]⟩
  have long : r/2 ≤ a := (div_le_div_of_nonneg_right lo.le (by norm_num)).trans
    (Classical.choose_spec (large_axis k))
  have dn : 0 ≤ d := Real.sqrt_nonneg _
  have bound : r^2 - sideSq (projected k j) ≤ d^2 := by
    rw [show d = Real.sqrt (r^2 - sideSq (projected k j)) from rfl, Real.sq_sqrt']
    exact le_max_left _ _
  refine ⟨low,?_⟩
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [e,bound,pow_le_pow_left₀ (frequency_nonneg k) hi 2,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_left (long.trans (le_add_of_nonneg_right dn)) (sub_nonneg.mpr low)]

private def label (r : ℝ) (k : RefGrid) :=
  let j := mainAxis k
  let b := projected k j
  (j,decide (k j < 0), b, |k j| - ⌊innerEnd r b⌋)

private theorem label_injective (r : ℝ) : Function.Injective (label r) := by
  intro k l eq
  simp only [label,Prod.mk.injEq,decide_eq_decide] at eq
  obtain ⟨axis,sign,tail,depth⟩ := eq
  rw [tail] at depth
  rw [← axis] at sign tail depth
  funext i
  by_cases e : i = mainAxis k
  · rw [e]
    rw [abs_eq_max_neg,abs_eq_max_neg] at depth
    omega
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq e
  exact congrFun tail i

private def latticeBox (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (- (⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ)

private theorem latticeBox_mem {n : ℕ} {R : ℝ} {a : Fin n → ℤ}
    (cap : ∀ i, |(a i : ℝ)| ≤ R) : a ∈ latticeBox n R := by
  rw [latticeBox, Fintype.mem_piFinset]
  intro j
  have cmp : (a j).natAbs ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using cap j)
  rw [Finset.mem_Icc]
  omega

private theorem latticeBox_card (n : ℕ) {R : ℝ} (pos : 0 ≤ R) :
    ((latticeBox n R).card : ℝ) ≤ (2*R+1)^n := by
  rw [latticeBox, Fintype.card_piFinset_const, Int.card_Icc,
    show ((⌊R⌋₊:ℤ)+1 - -⌊R⌋₊).toNat = 2*⌊R⌋₊+1 by omega]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Nat.floor_le pos]) n

private theorem coord_bound (k : RefGrid) (j : Fin 3) : |(k j : ℝ)| ≤ frequency k := by
  rw [← Complex.norm_intCast]
  exact PiLp.norm_apply_le (refVector k) j

theorem annulus_inner_card {h : ℝ} (hh : 1 ≤ h) (S : Finset RefGrid) :
    ((S.filter fun k => frequency k ≤ h).card : ℝ) ≤ 27*h^3 := by
  have sub : (S.filter fun k => frequency k ≤ h) ⊆ latticeBox 3 h := by
    intro k hk
    exact latticeBox_mem fun i => (coord_bound k i).trans (Finset.mem_filter.mp hk).2
  have h0 := zero_le_one.trans hh
  refine ((Nat.cast_le.mpr (Finset.card_le_card sub)).trans (latticeBox_card 3 h0)).trans ?_
  refine (pow_le_pow_left₀ (by positivity) (show 2*h+1 ≤ 3*h by linarith) 3).trans_eq ?_
  ring

private def codes (r h : ℝ) :=
  (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset Bool) ×ˢ latticeBox 2 (2*r) ×ˢ
    Finset.Icc 0 (⌊7*h⌋₊ : ℤ)

private theorem label_mem {r h : ℝ} (hh : 1 ≤ h) (hr : h ≤ r)
    {k : RefGrid} (lo : r < frequency k) (hi : frequency k ≤ r+h) :
    label r k ∈ codes r h := by
  let j := mainAxis k
  let d := innerEnd r (projected k j)
  have bd : d ≤ |(k j : ℝ)| ∧ |(k j : ℝ)| ≤ d + 6*h := axis_thickness hh hr lo hi
  have lp : ⌊d⌋ ≤ |k j| := by
    exact_mod_cast (Int.floor_le d).trans bd.1
  have hp : |k j| - ⌊d⌋ ≤ ⌊7*h⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith only [bd.2,hh,Int.lt_floor_add_one d]
  rw [← Int.natCast_floor_eq_floor (show 0 ≤ 7*h by linarith)] at hp
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨?_,Finset.mem_Icc.mpr ⟨sub_nonneg.mpr lp,hp⟩⟩⟩⟩
  apply latticeBox_mem
  intro i
  exact (coord_bound k _).trans (by linarith only [hi,hr])

/-- Count a thin spherical shell by its two transverse coordinates,
the large axis and sign, and the depth on the line above its inner endpoint. -/
theorem annulus_outer_card {r h : ℝ} (hh : 1 ≤ h) (hr : h ≤ r) (S : Finset RefGrid) :
    ((S.filter fun k => r < frequency k ∧ frequency k ≤ r+h).card : ℝ) ≤
      1200*r^2*h := by
  let A := S.filter fun k => r < frequency k ∧ frequency k ≤ r+h
  have into : Set.MapsTo (label r) A (codes r h) := by
    intro k hk
    obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp hk
    exact label_mem hh hr lo hi
  refine (Nat.cast_le.mpr (Finset.card_le_card_of_injOn _ into (label_injective r).injOn)).trans ?_
  simp only [codes,Finset.card_product,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,
    Int.card_Icc,sub_zero,show (↑⌊7*h⌋₊+1 : ℤ).toNat = ⌊7*h⌋₊+1 by omega]
  push_cast
  have bound : ((latticeBox 2 (2*r)).card : ℝ) ≤ (5*r)^2 :=
    (latticeBox_card 2 (by linarith : 0 ≤ 2*r)).trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have thick : (⌊7*h⌋₊ : ℝ)+1 ≤ 8*h := by linarith only [hh,Nat.floor_le (by linarith : 0 ≤ 7*h)]
  linarith only [mul_le_mul bound thick (by positivity) (by positivity)]

end PeriodicFlow
