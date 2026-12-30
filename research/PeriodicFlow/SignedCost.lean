import PeriodicFlow.LogPackStock
import PeriodicFlow.SignedWeights

/-! A signed, finite measurement. Retain the exchange signs, including
the direction of time, and deduct one copy of critical dissipation. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped InnerProductSpace

def signedRoot (K : ℝ) (k : RefGrid) := Real.sqrt (signedWeight K k)

theorem signed_root_sq (K : ℝ) (k : RefGrid) : signedRoot K k ^ 2 = signedWeight K k :=
  Real.sq_sqrt (signed_weight_nonneg _ _)

def signedInput (H K : ℝ) (u : ℝ → Spectrum) (t : ℝ) :=
  signedExchange H K (velocity frequency (u t)) - bandDiss H u (signedRoot K) t

theorem signed_row_bound {v : Spectrum} (phys : PhysicalData v) (k : RefGrid)
    (Q : Finset RefGrid) :
    |∑ q ∈ Q, triExchange v k q| ≤ ‖v k‖ *
      ∑ q ∈ Q, triadAltitude k q * ‖v (k-q)‖ * ‖v q‖ := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ =>
    (triad_projection phys k q).trans_eq (by ring))

private theorem signed_mode (absorb : TriadAbsorbRule) {w r x a m : ℝ}
    (hr : 0 < r) (hw : 0 ≤ w) (wr : w ≤ r) (row : |a| ≤ x*m) :
    2 * |w * a| ≤ r^2*w*x^2 + m^2/r := by
  have one := mul_le_mul_of_nonneg_left (absorb r x m |a| hr row) hw
  have two := mul_le_mul_of_nonneg_right wr (div_nonneg (sq_nonneg m) hr.le)
  rw [abs_mul,abs_of_nonneg hw]
  apply le_of_mul_le_mul_left _ hr
  linarith only [one,two]

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t K H : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
include cut

theorem signed_input_cont (H K : ℝ) : ContinuousOn (signedInput H K u) (Icc 0 T) := by
  let v := fun r => velocity frequency (u r)
  have c (k : RefGrid) : ContinuousOn (fun r => v r k) (Icc 0 T) := cut.path.vel.cont k
  change ContinuousOn (fun t => signedExchange H K (v t) - bandDiss H u (signedRoot K) t) _
  apply ContinuousOn.sub
  · refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ => ?_
    have work : ContinuousOn (fun r => Complex.I * ⟪refVector k, v r (k-q)⟫_ℂ *
        ⟪v r k, v r q⟫_ℂ) (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_const.inner (c (k-q)))).mul ((c k).inner (c q))
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn work).neg
  exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((c k).norm.pow 2)

include data

theorem signed_exchange_bound (absorb : TriadAbsorbRule) (ht : t ∈ Icc (0:ℝ) T) (H K : ℝ) :
    |signedExchange H K (velocity frequency (u t))| ≤
      bandDiss H u (signedRoot K) t + triadPrefix H u H t := by
  have phys := cut.physical data (by positivity) t ht
  rw [signed_exchange_rows phys,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum,bandDiss,triadPrefix,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← Finset.mul_sum,signed_root_sq]
  have low : frequency k ≤ H := (log_finite H).mem_toFinset.mp hk
  rcases (frequency_nonneg k).eq_or_lt with hz|pos
  · have zero := le_antisymm ((signed_weight_le K k).trans hz.ge) (signed_weight_nonneg K k)
    simp [zero,← hz]
  rw [ite_eq_left ⟨pos,low⟩]
  exact signed_mode absorb pos (signed_weight_nonneg _ _) (signed_weight_le _ _)
    (signed_row_bound phys k _)

theorem signed_input_le (absorb : TriadAbsorbRule) (ht : t ∈ Icc (0:ℝ) T) (H K : ℝ) :
    signedInput H K u t ≤ triadPrefix H u H t := by
  unfold signedInput
  have work := (le_abs_self _).trans (signed_exchange_bound cut data absorb ht H K)
  linarith only [work]

end PeriodicFlow
