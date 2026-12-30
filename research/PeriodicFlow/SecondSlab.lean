import PeriodicFlow.BandSquare

/-! On each time interval, sum the coarsest squared velocity and the
squared changes across the dyadic cutoffs. Cauchy–Schwarz bounds the
finest budget increment by the number of terms times this sum. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def secondTotal (z : ℕ → ℝ → Spectrum) (n : ℕ) (t : ℝ) :=
  logBudget (z 0) t + ∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) t

private def secondStep (z : ℕ → ℝ → Spectrum) : ℕ → ℝ → ℝ
  | 0 => logSize (z 0)
  | i+1 => fun r => mass (velocity frequency (z (i+1) r - z i r))

variable {Z : Spectrum} {T s t : ℝ} {z g : ℕ → ℝ → Spectrum}
  (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
include cuts

private theorem second_step_cont (i : ℕ) :
    ContinuousOn (fun r => secondStep z i r ^ 2) (Icc 0 T) := by
  cases i with
  | zero => exact (cuts 0).path.vel.total.pow 2
  | succ i => exact (band_velocity (cuts i) (cuts (i+1))).total.pow 2

private theorem second_total_integral (n : ℕ) (ht : t ∈ Icc (0:ℝ) T) :
    secondTotal z n t = ∫ r in (0:ℝ)..t, ∑ i ∈ Finset.range (n+1), secondStep z i r ^ 2 := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  rw [intervalIntegral.integral_finsetSum (f := fun i r => secondStep z i r ^ 2)
    (fun i _ => ((second_step_cont cuts i).mono sub).intervalIntegrable_of_Icc ht.1),
    Finset.sum_range_succ', add_comm]
  rfl

private theorem second_total_cont (n : ℕ) :
    ContinuousOn (fun r => ∑ i ∈ Finset.range (n+1), secondStep z i r ^ 2) (Icc 0 T) :=
  continuousOn_finsetSum _ (fun i _ => second_step_cont cuts i)

private theorem second_diff (hr : s ∈ Icc (0:ℝ) T) (i : ℕ) : logSize (z (i+1)) s - logSize (z i) s ≤ secondStep z (i+1) s := by
  have cmp := sim_mass_error ((cuts (i+1)).path.vel.series s hr)
    ((cuts i).path.vel.series s hr) le_rfl
  have eq : velocity frequency (z (i+1) s - z i s) =
      velocity frequency (z (i+1) s) - velocity frequency (z i s) := by
    funext k
    simp only [velocity, Pi.sub_apply, smul_sub]
  rw [← eq] at cmp
  exact (abs_le.mp cmp).2

private theorem second_step_bound (n : ℕ) (hr : s ∈ Icc (0:ℝ) T) :
    logSize (z n) s ^ 2 ≤ ((n:ℝ)+1) * ∑ i ∈ Finset.range (n+1), secondStep z i s ^ 2 := by
  have bound : logSize (z n) s ≤ ∑ i ∈ Finset.range (n+1), secondStep z i s := by
    have cmp := Finset.sum_le_sum (s := Finset.range n) (fun i _ => second_diff cuts hr i)
    rw [Finset.sum_range_sub (fun i => logSize (z i) s)] at cmp
    rw [Finset.sum_range_succ']
    exact sub_le_iff_le_add.mp cmp
  refine (pow_le_pow_left₀ (mass_nonneg _) bound 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n+1))
    (fun _ => (1:ℝ)) (fun i => secondStep z i s)

/-- The sum of the coarsest budget and the successive square costs increases with time. -/
theorem second_total_mono (n : ℕ) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    secondTotal z n s ≤ secondTotal z n t := by
  rw [second_total_integral cuts n ⟨hs, st.trans ht⟩,
    second_total_integral cuts n ⟨hs.trans st, ht⟩]
  exact intervalIntegral.integral_mono_interval le_rfl hs st
    (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (((second_total_cont cuts n).mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc
      (hs.trans st))

/-- The bound uses only costs incurred between the two times. -/
theorem second_slab (n : ℕ) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    logBudget (z n) t - logBudget (z n) s ≤
      ((n:ℝ)+1) * (secondTotal z n t - secondTotal z n s) := by
  have a : ContinuousOn (fun r => logSize (z n) r ^ 2) (Icc 0 T) :=
    (cuts n).path.vel.total.pow 2
  have b := second_total_cont cuts n
  have sub := Icc_subset_Icc hs ht
  have subT := Icc_subset_Icc (le_refl (0:ℝ)) ht
  have subS := Icc_subset_Icc (le_refl (0:ℝ)) (st.trans ht)
  rw [second_total_integral cuts n ⟨hs.trans st, ht⟩,
    second_total_integral cuts n ⟨hs, st.trans ht⟩, logBudget, logBudget,
    intervalIntegral.integral_interval_sub_left
      ((a.mono subT).intervalIntegrable_of_Icc (hs.trans st))
      ((a.mono subS).intervalIntegrable_of_Icc hs),
    intervalIntegral.integral_interval_sub_left
      ((b.mono subT).intervalIntegrable_of_Icc (hs.trans st))
      ((b.mono subS).intervalIntegrable_of_Icc hs),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on st ((a.mono sub).intervalIntegrable_of_Icc st)
    (((b.mono sub).intervalIntegrable_of_Icc st).const_mul _) fun _ hr =>
      second_step_bound cuts n (sub hr)

private theorem strip_point {h l n : ℕ} (hl : h ≤ l) (ln : l ≤ n)
    (hr : s ∈ Icc (0:ℝ) T) :
    logSize (z l) s ^ 2 ≤ 2 * logSize (z h) s ^ 2 +
      2*((l-h:ℕ):ℝ) * ∑ i ∈ Finset.range (n+1), secondStep z i s ^ 2 := by
  let d := fun i => secondStep z (i+1) s
  have cmp := Finset.sum_le_sum (s := Finset.Ico h l) (fun i _ => second_diff cuts hr i)
  rw [Finset.sum_Ico_eq_sub _ hl, Finset.sum_range_sub (fun i => logSize (z i) s),
    Finset.sum_range_sub (fun i => logSize (z i) s)] at cmp
  have up : logSize (z l) s ≤ logSize (z h) s + ∑ i ∈ Finset.Ico h l, d i := by
    unfold d
    linarith only [cmp]
  have cs : (∑ i ∈ Finset.Ico h l, d i)^2 ≤
      ((l-h:ℕ):ℝ) * ∑ i ∈ Finset.Ico h l, d i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico h l) (fun _ => (1:ℝ)) d
  have sub : Finset.Ico h l ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le ln)
  have le : (∑ i ∈ Finset.Ico h l, d i ^ 2) ≤ ∑ i ∈ Finset.range (n+1), secondStep z i s ^ 2 := by
    rw [Finset.sum_range_succ']
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  have pos : 0 ≤ logSize (z l) s := mass_nonneg _
  have top := cs.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) (l-h)))
  linarith only [pow_le_pow_left₀ pos up 2,top,
    sq_nonneg (logSize (z h) s - ∑ i ∈ Finset.Ico h l, d i)]

/-- Cauchy–Schwarz uses the separation between h and l. The resulting
sum of squared changes is then enlarged to the full cumulative cost. -/
theorem second_strip {h l n : ℕ} (hl : h ≤ l) (ln : l ≤ n)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    logBudget (z l) t - logBudget (z l) s ≤
      2 * (logBudget (z h) t - logBudget (z h) s) +
        2*((l-h:ℕ):ℝ)*(secondTotal z n t - secondTotal z n s) := by
  have a : ContinuousOn (fun r => logSize (z l) r ^ 2) (Icc 0 T) :=
    (cuts l).path.vel.total.pow 2
  have b : ContinuousOn (fun r => logSize (z h) r ^ 2) (Icc 0 T) :=
    (cuts h).path.vel.total.pow 2
  have d := second_total_cont cuts n
  have sub := Icc_subset_Icc hs ht
  have subT := Icc_subset_Icc (le_refl (0:ℝ)) ht
  have subS := Icc_subset_Icc (le_refl (0:ℝ)) (st.trans ht)
  have ib := (b.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have idiff := (d.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  rw [second_total_integral cuts n ⟨hs.trans st, ht⟩,
    second_total_integral cuts n ⟨hs, st.trans ht⟩]
  unfold logBudget
  rw [intervalIntegral.integral_interval_sub_left
      ((a.mono subT).intervalIntegrable_of_Icc (hs.trans st))
      ((a.mono subS).intervalIntegrable_of_Icc hs),
    intervalIntegral.integral_interval_sub_left
      ((b.mono subT).intervalIntegrable_of_Icc (hs.trans st))
      ((b.mono subS).intervalIntegrable_of_Icc hs),
    intervalIntegral.integral_interval_sub_left
      ((d.mono subT).intervalIntegrable_of_Icc (hs.trans st))
      ((d.mono subS).intervalIntegrable_of_Icc hs),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ib.const_mul 2) (idiff.const_mul _)]
  exact intervalIntegral.integral_mono_on st ((a.mono sub).intervalIntegrable_of_Icc st)
    ((ib.const_mul _).add (idiff.const_mul _)) fun _ hr => strip_point cuts hl ln (sub hr)

end PeriodicFlow
