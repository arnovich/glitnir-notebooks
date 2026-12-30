import PeriodicFlow.AnnulusPair
import PeriodicFlow.NeighbourVariable

/-! Discard the pairs whose cubed radial gap is at most η times the
squared source weight. Each source radius now has its own annulus. -/
noncomputable section
namespace PeriodicFlow
open Set

private def adaptiveShell (V : Spectrum) (d : RefGrid → ℝ) (k q : RefGrid) :=
  if (1 ≤ d q ∧ d q ≤ frequency q) ∧ frequency q < frequency k ∧ frequency k ≤ frequency q + d q
  then 2*d q*‖V q‖ else 0

private theorem adaptive_pair {V : Spectrum} (data : PhysicalData V) {h η : ℝ} (hh : 1 ≤ h)
    {w d : RefGrid → ℝ} (hw : BandWeight w) (cap : ∀ q, w q ≤ frequency q)
    (he1 : η ≤ 1) (dn : ∀ q, 0 ≤ d q) (cube : ∀ q, d q ^ 3 = η * w q ^ 2)
    (k q : RefGrid) :
    |(if h < frequency q ∧ h < frequency k - frequency q then
       (w k ^ 2 - w q ^ 2) * triExchange V k q else 0) -
     (if h < frequency q ∧ h < frequency k - frequency q ∧
        η * w q ^ 2 < (frequency k - frequency q)^3 then
       (w k ^ 2 - w q ^ 2) * triExchange V k q else 0)| ≤
     (frequency k*w k*‖V k‖ * ‖V (k-q)‖) * adaptiveShell V d k q := by
  have wk := hw.nonneg k
  have wq := hw.nonneg q
  have kn := frequency_nonneg k
  have qn := frequency_nonneg q
  have width := dn q
  have shell : 0 ≤ adaptiveShell V d k q := by unfold adaptiveShell; split <;> positivity
  by_cases skip : h < frequency q ∧ h < frequency k - frequency q
  swap
  · have no : ¬ (h < frequency q ∧ h < frequency k - frequency q ∧
        η * w q ^ 2 < (frequency k - frequency q)^3) := fun h => skip ⟨h.1,h.2.1⟩
    rw [ite_eq_right skip, ite_eq_right no, sub_self, abs_zero]
    positivity
  obtain ⟨big,gap⟩ := skip
  simp only [big,gap,true_and,ite_true]
  by_cases keep : η * w q ^ 2 < (frequency k - frequency q)^3
  · rw [ite_eq_left keep,sub_self,abs_zero]
    positivity
  have ord : frequency q < frequency k := by linarith only [gap,hh]
  have close : frequency k - frequency q ≤ d q := by
    rw [← pow_le_pow_iff_left₀ (sub_nonneg.mpr ord.le) width (show (3:ℕ) ≠ 0 by decide),cube]
    exact le_of_not_gt keep
  have fit : d q ≤ frequency q := by
    rw [← pow_le_pow_iff_left₀ width qn (show (3:ℕ) ≠ 0 by decide),cube]
    refine le_trans (mul_le_of_le_one_left (sq_nonneg _) he1) ?_
    exact (pow_le_pow_left₀ wq (cap q) 2).trans
      (pow_le_pow_right₀ (hh.trans big.le) (by decide))
  have ge := pow_le_pow_left₀ wq (hw.mono ord.le) 2
  rw [ite_eq_right keep,sub_zero,abs_mul,abs_of_nonneg (sub_nonneg.mpr ge),
    adaptiveShell,ite_eq_left ⟨⟨hh.trans (gap.le.trans close),fit⟩,ord,by linarith only [close]⟩]
  have diff : w k^2 - w q^2 ≤ 2*d q*w k := by
    have slope := (hw.slope ord.le).trans close
    have sum : w k+w q ≤ 2*w k := by linarith only [hw.mono ord.le]
    linarith only [mul_le_mul slope sum (by positivity) width]
  refine (mul_le_mul diff (tri_kernel data k q) (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (le_of_eq (show 2*d q*w k * (‖V k‖ *
    (‖V (k-q)‖ * (frequency k * ‖V q‖))) = _ by ring))
  gcongr

private theorem adaptive_shell_sum {w d : RefGrid → ℝ} {η : ℝ} (he : 0 ≤ η)
    (cube : ∀ q, d q ^ 3 = η * w q ^ 2) (V : Spectrum) (S : Finset RefGrid) :
    (∑ k ∈ S, ∑ q ∈ S, adaptiveShell V d k q ^ 2) ≤
      (4800*η)*(∑ q ∈ S, frequency q^2 * w q^2 * ‖V q‖^2) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases fit : 1 ≤ d q ∧ d q ≤ frequency q
  · have eq : (∑ k ∈ S, adaptiveShell V d k q ^ 2) =
        ∑ k ∈ S with frequency q < frequency k ∧ frequency k ≤ frequency q+d q,
          (2*d q*‖V q‖)^2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [adaptiveShell,fit,true_and]
      split <;> simp
    rw [eq,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (annulus_outer_card fit.1 fit.2 S)
      (sq_nonneg _)).trans_eq ?_
    exact (show 1200*frequency q^2*d q*(2*d q*‖V q‖)^2 =
      4800*(d q)^3*frequency q^2*‖V q‖^2 by ring).trans (by rw [cube]; ring)
  simpa [adaptiveShell,fit] using
    (show 0 ≤ 4800*η*(frequency q^2*w q^2*‖V q‖^2) by positivity)

/-- The extra omission costs at most a fixed fraction of the weighted
dissipation whenever η is sufficiently small relative to initial energy. -/
theorem adaptive_bound {N T t h η : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 1 ≤ h) (w : RefGrid → ℝ) (hw : BandWeight w)
    (cap : ∀ q, w q ≤ frequency q) (he : 0 ≤ η) (he1 : η ≤ 1) :
    (skipRate N u w h t - jumpRate N u w h η t)^2 ≤
      4800 * η * logKinetic N Z * (bandDiss N u w t)^2 := by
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
  let a := fun k q => frequency k*w k*‖V k‖ * ‖V (k-q)‖
  have capA : (∑ k ∈ S, ∑ q ∈ S, a k q ^ 2) ≤ bandDiss N u w t * logKinetic N Z := by
    unfold bandDiss
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have shift : (∑ q ∈ S, ‖V (k-q)‖^2) ≤ Real.sqrt (logKinetic N Z) ^ 2 :=
      annulus_shift support energy (Equiv.subLeft k)
    rw [Real.sq_sqrt en] at shift
    refine le_trans ?_ (mul_le_mul_of_nonneg_left shift (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by unfold a V; exact le_of_eq (by ring)
  let d := fun q => (η * w q ^ 2) ^ ((↑(3:ℕ) : ℝ)⁻¹)
  have dn (q) : 0 ≤ d q := by unfold d; positivity
  have cube (q) : d q ^ 3 = η * w q ^ 2 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have bd := annulus_cauchy S a _ capA (adaptive_shell_sum he cube V S)
  refine le_trans ?_ (bd.trans_eq ?_)
  · rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [skipRate, jumpRate, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    exact adaptive_pair (cut.physical data hn t ht) hh hw cap he1 dn cube k q
  · unfold S V bandDiss
    ring

end PeriodicFlow
