import PeriodicFlow.AnnulusPair
import PeriodicFlow.NeighbourDefs

/-! Neighbouring exchanges for a Lipschitz radial weight. The reverse
exchange is paired before taking absolute values, so the estimate uses
the difference of the weights even for modes on a plateau. -/
namespace PeriodicFlow
open Set

private theorem neighbour_pair {V : Spectrum} (data : PhysicalData V) {h : ℝ} (hh : 1 ≤ h)
    {w : RefGrid → ℝ} (hw : BandWeight w) (k q : RefGrid) :
    |(if w q ^ 2 < w k ^ 2 then (w k ^ 2 - w q ^ 2) * triExchange V k q else 0) -
     (if h < frequency q ∧ h < frequency k - frequency q then
       (w k ^ 2 - w q ^ 2) * triExchange V k q else 0)| ≤
     (2*frequency k*w k*‖V k‖ * (frequency q*‖V q‖)) * annulusLow V h k q +
     (2*frequency k*w k*‖V k‖ * ‖V (k-q)‖) * annulusHigh V h k q := by
  have hn := zero_le_one.trans hh
  have qn := frequency_nonneg q
  have kn := frequency_nonneg k
  have wk := hw.nonneg k
  have wq := hw.nonneg q
  have low : 0 ≤ annulusLow V h k q := by unfold annulusLow; split <;> positivity
  have high : 0 ≤ annulusHigh V h k q := by unfold annulusHigh; split <;> positivity
  by_cases keep : h < frequency q ∧ h < frequency k - frequency q
  · rw [ite_eq_left keep]
    have ge := pow_le_pow_left₀ wq (hw.mono (show frequency q ≤ frequency k by
      linarith only [keep.2,hn])) 2
    rcases ge.eq_or_lt with same | lt
    · simp [same]
      positivity
    rw [ite_eq_left lt, sub_self, abs_zero]
    positivity
  rw [ite_eq_right keep,sub_zero]
  by_cases lt : w q ^ 2 < w k ^ 2
  swap
  · rw [ite_eq_right lt,abs_zero]
    positivity
  rw [ite_eq_left lt,abs_mul,abs_of_nonneg (sub_nonneg.mpr lt.le)]
  have order : frequency q < frequency k := lt_of_not_ge
    (fun bad => lt.not_ge (pow_le_pow_left₀ wk (hw.mono bad) 2))
  have gap : w k^2 - w q^2 ≤ 2*(frequency k-frequency q)*w k := by
    have slope := hw.slope order.le
    have sum : w k+w q ≤ 2*w k := by linarith only [hw.mono order.le]
    linarith only [mul_le_mul slope sum (by positivity) (sub_nonneg.mpr order.le)]
  refine (mul_le_mul_of_nonneg_left (tri_kernel data k q) (sub_nonneg.mpr lt.le)).trans ?_
  by_cases small : frequency q ≤ h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [annulusLow,ite_eq_left small]
    have diff : w k^2 - w q^2 ≤ 2*frequency k*w k := by
      linarith only [gap,mul_nonneg qn wk]
    refine (mul_le_mul_of_nonneg_right diff (by positivity)).trans_eq ?_
    ring
  apply le_add_of_nonneg_of_le (by positivity)
  have big := lt_of_not_ge small
  have close : frequency k - frequency q ≤ h := le_of_not_gt (fun wide => keep ⟨big,wide⟩)
  rw [annulusHigh,ite_eq_left ⟨big,order,by linarith only [close]⟩]
  have diff : w k^2 - w q^2 ≤ 4*h*w k := by
    linarith only [gap,mul_le_mul_of_nonneg_right close wk,mul_nonneg hn wk]
  refine (mul_le_mul_of_nonneg_right diff (by positivity)).trans ?_
  refine le_trans ?_ (le_of_eq (show 4*h*w k * (‖V k‖ *
    (‖V (k-q)‖ * (frequency k * ‖V q‖))) = _ by ring))
  gcongr

/-- At every time the squared transfer discarded by the two gap tests
is controlled by the product of enstrophy and weighted dissipation. -/
theorem neighbour_bound {N T t h : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 1 ≤ h) (w : RefGrid → ℝ) (hw : BandWeight w) :
    (triFlow N u (fun k => w k ^ 2) t - skipRate N u w h t)^2 ≤
      40000 * h^3 * logKinetic N Z * viscRate N u t * bandDiss N u w t := by
  let S := (log_finite N).toFinset
  let V := velocity frequency (u t)
  have support (k : RefGrid) (hk : k ∉ S) : V k = 0 := by
    have out : N < frequency k :=
      lt_of_not_ge (fun bad => hk ((log_finite N).mem_toFinset.mpr bad))
    simp [V, velocity, cut.support t ht k out]
  have en : 0 ≤ logKinetic N Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have energy : (∑ k ∈ S, ‖V k‖ ^ 2) ≤ Real.sqrt (logKinetic N Z) ^ 2 := by
    rw [Real.sq_sqrt en]
    exact cut.decay data hn t ht
  have bound := annulus_weighted_products (fun k => 2*frequency k*w k) hh support energy
  have diss : (∑ k ∈ S, (2*frequency k*w k)^2 * ‖V k‖^2) = 4 * bandDiss N u w t := by
    rw [bandDiss,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold V
    ring
  rw [Real.sq_sqrt en,diss] at bound
  refine le_trans ?_ (bound.trans_eq ?_)
  · rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [tri_gap cut data hn ht, skipRate, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    exact neighbour_pair (cut.physical data hn t ht) hh hw k q
  · unfold S V viscRate
    ring

end PeriodicFlow
