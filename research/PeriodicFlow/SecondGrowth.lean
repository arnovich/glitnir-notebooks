import PeriodicFlow.SecondHits
import PeriodicFlow.SecondSlab

/-! On disjoint time intervals between successive budget hits the next
trajectory contributes at least a. Cauchy–Schwarz across the cutoffs
turns this into a harmonic lower bound for the accumulated changes. -/
namespace PeriodicFlow
open Filter Set

variable {T a : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))

include cuts

private theorem second_increment (i : ℕ) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t)
    (ht : t ≤ T) (ha : 0 < a) (pay : a ≤ logBudget (z (i+1)) t - logBudget (z (i+1)) s) :
    a * Real.log (((i+1:ℕ):ℝ)+2) - a * Real.log ((i:ℝ)+2) ≤
      secondTotal z (i+1) t - secondTotal z i s := by
  have cmp := pay.trans (second_slab cuts (i+1) hs st ht)
  have grow : secondTotal z i s ≤ secondTotal z (i+1) s := by
    have nn : 0 ≤ bandSquare (z (i+1)) (z i) s :=
      intervalIntegral.integral_nonneg hs fun _ _ => sq_nonneg _
    simp only [secondTotal,Finset.sum_range_succ]
    exact add_le_add le_rfl (le_add_of_nonneg_right nn)
  have h : Real.log (((i+1:ℕ):ℝ)+2) - Real.log ((i:ℝ)+2) ≤ 1/((i:ℝ)+2) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    rw [Nat.cast_succ]
    field_simp
    ring
  rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at cmp
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left h ha.le).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact ((div_le_iff₀' (by positivity : 0 < (i:ℝ)+2)).mpr cmp).trans (sub_le_sub_left grow _)

theorem second_growth (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    (ha : 0 < a) (small : a < 8 * Real.log 2) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, a * Real.log ((n:ℝ)+2) ≤
      C + ∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) T := by
  obtain ⟨t,hits⟩ := second_hits cuts data ht fail ha small
  obtain ⟨k,hk⟩ := eventually_atTop.1 hits
  let L := a * Real.log ((k:ℝ)+2) - secondTotal z k (t k)
  have step (n : ℕ) (hn : k ≤ n) :
      a * Real.log ((n:ℝ)+2) - secondTotal z n (t n) ≤ L := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      obtain ⟨mem,ordered,last,pay⟩ := hk i hi
      have inc := second_increment cuts i mem.1 ordered last ha pay
      linarith only [inc,ih]
  refine ⟨L + logBudget (z 0) T,?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  have mem := (hk n hn).1
  have cmp := second_total_mono cuts n mem.1 mem.2 (le_refl T)
  rw [show L + logBudget (z 0) T + _ = L + secondTotal z n T from add_assoc _ _ _]
  linarith only [step n hn,cmp]

end PeriodicFlow
