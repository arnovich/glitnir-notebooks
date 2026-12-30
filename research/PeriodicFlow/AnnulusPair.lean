import PeriodicFlow.AnnulusCount

/-! The two discarded regions require different Cauchy--Schwarz pairings.
A low input is counted in a ball; for a high input the output lies on
a thin shell. -/
noncomputable section
namespace PeriodicFlow

def annulusLow (V : Spectrum) (h : ℝ) (k q : RefGrid) :=
  if frequency q ≤ h then ‖V (k-q)‖ else 0

def annulusHigh (V : Spectrum) (h : ℝ) (k q : RefGrid) :=
  if h < frequency q ∧ frequency q < frequency k ∧ frequency k ≤ frequency q+h
  then 2*h*‖V q‖ else 0

theorem annulus_pair {V : Spectrum} (data : PhysicalData V) {h : ℝ} (hh : 1 ≤ h)
    (k q : RefGrid) :
    |(if frequency q ^ 2 < frequency k ^ 2 then
       (frequency k ^ 2 - frequency q ^ 2) * triExchange V k q else 0) -
     (if h < frequency q ∧ h < frequency k - frequency q then
       (frequency k ^ 2 - frequency q ^ 2) * triExchange V k q else 0)| ≤
     (frequency k^2*‖V k‖ * (frequency q*‖V q‖)) * annulusLow V h k q +
     (frequency k^2*‖V k‖ * ‖V (k-q)‖) * annulusHigh V h k q := by
  have hn := zero_le_one.trans hh
  have qn := frequency_nonneg q
  have kn := frequency_nonneg k
  have low : 0 ≤ annulusLow V h k q := by unfold annulusLow; split <;> positivity
  have high : 0 ≤ annulusHigh V h k q := by unfold annulusHigh; split <;> positivity
  by_cases lt : frequency q ^ 2 < frequency k ^ 2
  · rw [ite_eq_left lt]
    have order : frequency q < frequency k := lt_of_not_ge
      (fun bad => lt.not_ge (pow_le_pow_left₀ kn bad 2))
    by_cases keep : h < frequency q ∧ h < frequency k - frequency q
    · rw [ite_eq_left keep,sub_self,abs_zero]
      positivity
    rw [ite_eq_right keep,sub_zero,abs_mul,abs_of_nonneg (sub_nonneg.mpr lt.le)]
    refine (mul_le_mul_of_nonneg_left (tri_kernel data k q) (sub_nonneg.mpr lt.le)).trans ?_
    by_cases small : frequency q ≤ h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [annulusLow,ite_eq_left small]
      refine (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _))
        (by positivity)).trans_eq ?_
      ring
    apply le_add_of_nonneg_of_le (by positivity)
    have big := lt_of_not_ge small
    have gap : frequency k ≤ frequency q+h :=
      by linarith only [le_of_not_gt (fun wide => keep ⟨big,wide⟩)]
    rw [annulusHigh,ite_eq_left ⟨big,order,gap⟩]
    have diff : frequency k^2 - frequency q^2 ≤ 2*h*frequency k := by
      linarith only [mul_le_mul (show frequency k-frequency q ≤ h by linarith only [gap])
        (show frequency k+frequency q ≤ 2*frequency k by linarith only [order]) (by positivity) hn]
    refine (mul_le_mul_of_nonneg_right diff (by positivity)).trans ?_
    refine le_trans ?_ (le_of_eq (show 2*h*frequency k * (‖V k‖ *
      (‖V (k-q)‖ * (frequency k * ‖V q‖))) = _ by ring))
    gcongr
  have skip : ¬ (h < frequency q ∧ h < frequency k - frequency q) := by
    intro keep
    exact lt (pow_lt_pow_left₀ (by linarith only [keep.2,hn] : frequency q < frequency k)
      qn (by decide))
  rw [ite_eq_right lt,ite_eq_right skip,sub_self,abs_zero]
  positivity

theorem annulus_cauchy (S : Finset RefGrid) (f g : RefGrid → RefGrid → ℝ)
    {A B : ℝ} (hf : (∑ k ∈ S, ∑ q ∈ S, f k q ^ 2) ≤ A)
    (hg : (∑ k ∈ S, ∑ q ∈ S, g k q ^ 2) ≤ B) :
    (∑ k ∈ S, ∑ q ∈ S, f k q * g k q) ^ 2 ≤ A * B := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S)
    (fun p => f p.1 p.2) (fun p => g p.1 p.2)
  simp only [Finset.sum_product] at cs
  have nn (a : RefGrid → RefGrid → ℝ) : 0 ≤ ∑ k ∈ S, ∑ q ∈ S, a k q ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact cs.trans (mul_le_mul hf hg (nn g) ((nn f).trans hf))

theorem annulus_shift {V : Spectrum} {S : Finset RefGrid} {E : ℝ}
    (support : ∀ k ∉ S, V k = 0) (energy : (∑ k ∈ S, ‖V k‖^2) ≤ E^2)
    (shift : RefGrid ≃ RefGrid) : (∑ k ∈ S, ‖V (shift k)‖^2) ≤ E^2 := by
  let W := fun k => ‖V k‖^2
  have off : ∀ k ∉ S, W k = 0 := by
    intro k hk
    simp [W,support k hk]
  have summ : Summable W := summable_of_ne_finset_zero off
  have move := shift.summable_iff.mpr summ
  refine le_trans ?_ energy
  refine (move.sum_le_tsum S (fun k _ => sq_nonneg _)).trans_eq ?_
  rw [shift.tsum_eq W,tsum_eq_sum off]

private theorem annulus_low_sq {V : Spectrum} {S : Finset RefGrid} {h E : ℝ}
    (hh : 1 ≤ h) (support : ∀ k ∉ S, V k = 0)
    (energy : (∑ k ∈ S, ‖V k‖^2) ≤ E^2) :
    (∑ k ∈ S, ∑ q ∈ S, annulusLow V h k q ^ 2) ≤ (27*h^3)*E^2 := by
  let L := S.filter fun q => frequency q ≤ h
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _ ∈ L, E^2) ?_ ?_
  · rw [show (∑ _ ∈ L, E^2) = ∑ q ∈ S, if frequency q ≤ h then E^2 else 0
      by unfold L; rw [Finset.sum_filter]]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases small : frequency q ≤ h
    · simp only [annulusLow, ite_eq_left small]
      exact annulus_shift support energy (Equiv.subRight q)
    simp [annulusLow,small]
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (annulus_inner_card hh S) (sq_nonneg _)

private theorem annulus_high_sq {h : ℝ} (hh : 1 ≤ h) (V : Spectrum) (S : Finset RefGrid) :
    (∑ k ∈ S, ∑ q ∈ S, annulusHigh V h k q ^ 2) ≤
      (4800*h^3)*(∑ q ∈ S, frequency q^2 * ‖V q‖^2) := by
  have hn := zero_le_one.trans hh
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases big : h < frequency q
  · have eq : (∑ k ∈ S, annulusHigh V h k q ^ 2) =
        ∑ k ∈ S with frequency q < frequency k ∧ frequency k ≤ frequency q+h,
          (2*h*‖V q‖)^2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [annulusHigh,big,true_and]
      split <;> simp
    rw [eq,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (annulus_outer_card hh big.le S)
      (sq_nonneg _)).trans_eq ?_
    ring
  simpa [annulusHigh,big] using
    (show 0 ≤ 4800*h^3*(frequency q^2 * ‖V q‖^2) by positivity)

/-- The factor on the output mode is arbitrary, so the estimate also
controls dissipation for a radial weight other than enstrophy. -/
theorem annulus_weighted_products (A : RefGrid → ℝ) {V : Spectrum} {S : Finset RefGrid} {h E : ℝ}
    (hh : 1 ≤ h) (support : ∀ k ∉ S, V k = 0)
    (energy : (∑ k ∈ S, ‖V k‖^2) ≤ E^2) :
    (∑ k ∈ S, ∑ q ∈ S,
      ((A k*‖V k‖ * (frequency q*‖V q‖)) * annulusLow V h k q +
       (A k*‖V k‖ * ‖V (k-q)‖) * annulusHigh V h k q))^2 ≤
     10000*h^3*E^2*(∑ k ∈ S, frequency k ^ 2 * ‖V k‖ ^ 2)*
       (∑ k ∈ S, A k ^ 2 * ‖V k‖ ^ 2) := by
  let D := ∑ k ∈ S, frequency k^2 * ‖V k‖^2
  let P := ∑ k ∈ S, A k^2 * ‖V k‖^2
  let a := fun k q => (A k*‖V k‖ * (frequency q*‖V q‖))
  let b := fun k q => (A k*‖V k‖ * ‖V (k-q)‖)
  have bdA : (∑ k ∈ S, ∑ q ∈ S, a k q ^ 2) ≤ P*D := by
    unfold P
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold D
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by unfold a; exact le_of_eq (by ring)
  have bdB : (∑ k ∈ S, ∑ q ∈ S, b k q ^ 2) ≤ P*E^2 := by
    unfold P
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have shift : (∑ q ∈ S, ‖V (k-q)‖^2) ≤ E^2 := annulus_shift support energy (Equiv.subLeft k)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left shift (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by unfold b; exact le_of_eq (by ring)
  let x := ∑ k ∈ S, ∑ q ∈ S, a k q * annulusLow V h k q
  let y := ∑ k ∈ S, ∑ q ∈ S, b k q * annulusHigh V h k q
  have low : x^2 ≤ P*D*(27*h^3*E^2) :=
    annulus_cauchy S a _ bdA (annulus_low_sq hh support energy)
  have high : y^2 ≤ P*E^2*(4800*h^3*D) :=
    annulus_cauchy S b _ bdB (annulus_high_sq hh V S)
  simp only [Finset.sum_add_distrib]
  change (x+y)^2 ≤ 10000*h^3*E^2*D*P
  have dp : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have pp : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  have hn := zero_le_one.trans hh
  linarith only [sq_nonneg (x-y),low,high,show 0 ≤ h^3*E^2*D*P by positivity]

theorem annulus_products {V : Spectrum} {S : Finset RefGrid} {h E : ℝ}
    (hh : 1 ≤ h) (support : ∀ k ∉ S, V k = 0)
    (energy : (∑ k ∈ S, ‖V k‖^2) ≤ E^2) :
    (∑ k ∈ S, ∑ q ∈ S,
      ((frequency k^2*‖V k‖ * (frequency q*‖V q‖)) * annulusLow V h k q +
       (frequency k^2*‖V k‖ * ‖V (k-q)‖) * annulusHigh V h k q))^2 ≤
     10000*h^3*E^2*(∑ k ∈ S, frequency k ^ 2 * ‖V k‖ ^ 2)*
       (∑ k ∈ S, frequency k ^ 4 * ‖V k‖ ^ 2) := by
  have bound := annulus_weighted_products (fun k => frequency k^2) hh support energy
  simpa only [← pow_mul] using bound

end PeriodicFlow
