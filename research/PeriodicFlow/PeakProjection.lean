import PeriodicFlow.BandAbsolute
import PeriodicFlow.PeakMoment

/-! Estimate the defect using moments of the finer trajectory. The
projection removes modes above K from the fine path at N, so every
mode of the defect also has to be paid for in the retained dynamics. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

private def peakWeight (p : ℕ) (X : Spectrum) : Spectrum :=
  fun k => frequency k ^ p • X k

variable {N K t L : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}

private theorem peak_project {X : Spectrum} (p : ℕ) (hk : 0 < K) (nested : K ≤ N)
    (sum : Summable fun k => frequency k ^ p * ‖X k‖) :
    mass (peakWeight p (logProject N X)) + K^p * mass (logProject K X - logProject N X) ≤
      2 * peakMoment p X := by
  let a := fun k => ‖peakWeight p (logProject N X) k‖
  let b := fun k => K^p * ‖(logProject K X - logProject N X) k‖
  have cmp (k : RefGrid) : a k + b k ≤ 2 * (frequency k ^ p * ‖X k‖) := by
    simp only [a,b,peakWeight,norm_smul,Real.norm_of_nonneg
      (pow_nonneg (frequency_nonneg _) p),Pi.sub_apply,logProject,two_mul]
    by_cases keep : frequency k ≤ N
    · rw [ite_eq_left keep]
      refine add_le_add le_rfl ?_
      by_cases small : frequency k ≤ K
      · rw [ite_eq_left small,sub_self,norm_zero,mul_zero]
        exact mul_nonneg (pow_nonneg (frequency_nonneg _) _) (norm_nonneg _)
      rw [ite_eq_right small,zero_sub,norm_neg]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le (le_of_not_ge small) p)
        (norm_nonneg _)
    have big : ¬ frequency k ≤ K := fun h => keep (h.trans nested)
    simp only [ite_eq_right keep,ite_eq_right big,sub_self,norm_zero,mul_zero,add_zero]
    exact add_nonneg (mul_nonneg (pow_nonneg (frequency_nonneg _) _) (norm_nonneg _))
      (mul_nonneg (pow_nonneg (frequency_nonneg _) _) (norm_nonneg _))
  have ha (k : RefGrid) : 0 ≤ a k := norm_nonneg _
  have hb (k : RefGrid) : 0 ≤ b k := mul_nonneg (pow_nonneg hk.le _) (norm_nonneg _)
  have sa : Summable a := .of_nonneg_of_le ha
    (fun k => (le_add_of_nonneg_right (hb k)).trans (cmp k)) (sum.mul_left 2)
  have sb : Summable b := .of_nonneg_of_le hb
    (fun k => (le_add_of_nonneg_left (ha k)).trans (cmp k)) (sum.mul_left 2)
  have bound := (sa.add sb).tsum_le_tsum cmp (sum.mul_left 2)
  rw [sa.tsum_add sb] at bound
  simpa only [a,b,tsum_mul_left,peakMoment,mass] using bound

private theorem peak_force (cut : LogCut N t Z u f) (data : PhysicalData Z) (p : ℕ)
    (hk : 0 < K) (nested : K ≤ N) (s : ℝ) (mem : s ∈ Icc (0:ℝ) t)
    (cap : logSize u s ≤ L) :
    mass (peakWeight p (f s)) + K^p * bandDefect N K u s ≤
      drag frequency (peakWeight p (u s)) + peakFactor p * L^p * logSize u s ^ 2 := by
  obtain ⟨sum,flux_bound⟩ := peak_flux (cut.physical data (hk.trans_le nested) s mem) p cap
  have drag_eq : peakMoment (p+1) (velocity frequency (u s)) =
      drag frequency (peakWeight p (u s)) := by
    unfold peakMoment drag
    apply tsum_congr
    intro k
    simp only [velocity,peakWeight,norm_smul,Real.norm_of_nonneg (frequency_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (frequency_nonneg _) p),pow_succ]
    ring
  rw [drag_eq] at flux_bound
  rw [show f s = logProject N (flux refDirection (velocity frequency (u s))) from
    funext (cut.source s mem)]
  exact (peak_project p hk nested sum).trans flux_bound

/-- The retained moment and the projection discrepancy share one budget. -/
theorem peak_retained (cut : LogCut N t Z u f) (data : PhysicalData Z) (p : ℕ) (hk : 0 < K) (nested : K ≤ N)
    (ht : 0 ≤ t) (cap : ∀ s ∈ Icc (0:ℝ) t, logSize u s ≤ L) :
    peakMoment p (u t) + K^p * bandSeed N K t Z u ≤
      2 * peakMoment p (inverseWeight Z) + peakFactor p * L^p * logBudget u t := by
  have inv : PhysicalData (inverseWeight Z) := inverse_data (x := mass (inverseWeight Z))
    ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
  have init := peak_project p hk nested (inv.rapid p)
  have reg : Regular t (fun s => peakWeight p (u s)) := by
    apply log_regular_on (N := N) (fun k => (cut.path.reg.cont k).const_smul (frequency k ^ p))
    intro s hs k outside
    simp [cut.support s hs k outside]
  have force : Regular t (fun s => peakWeight p (f s)) := by
    apply log_regular_on (N := N) (fun k =>
      (cut.path.forcing.cont k).const_smul (frequency k ^ p))
    intro s hs k outside
    simp [cut.source s hs k,not_le.mpr outside]
  have lap : Regular t (fun s k => frequency k ^ 2 • peakWeight p (u s) k) := by
    apply log_regular_on (N := N) (fun k => (reg.cont k).const_smul (frequency k ^ 2))
    intro s hs k outside
    simp [peakWeight,cut.support s hs k outside]
  have deriv (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
      HasDerivAt (fun x => peakWeight p (u x) k)
        (peakWeight p (f s) k - frequency k ^ 2 • peakWeight p (u s) k) s := by
    have d := (cut.path.eqn k s hs).const_smul (frequency k ^ p)
    rw [smul_sub,smul_comm (frequency k ^ p) (frequency k ^ 2)] at d
    exact d
  have bal := spectral_balance frequency (fun s => peakWeight p (u s))
    (fun s => peakWeight p (f s)) reg force lap deriv t (right_mem_Icc.mpr ht)
  rw [show u 0 = logProject N (inverseWeight Z) from funext cut.init] at bal
  have sf := force.total.intervalIntegrable_of_Icc (μ := volume) ht
  have sd := ((band_defect_cont cut K).intervalIntegrable_of_Icc (μ := volume) ht).const_mul (K^p)
  have sl := (continuous_drag frequency (fun s => peakWeight p (u s)) lap).intervalIntegrable_of_Icc
    (μ := volume) ht
  have sc := ((cut.path.vel.total.pow 2).intervalIntegrable_of_Icc (μ := volume) ht).const_mul
    (peakFactor p * L^p)
  have paid := intervalIntegral.integral_mono_on ht (sf.add sd) (sl.add sc)
    (fun s hs => peak_force cut data p hk nested s hs (cap s hs))
  rw [intervalIntegral.integral_add sf sd,intervalIntegral.integral_add sl sc,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at paid
  simp only [Pi.pow_apply] at paid
  unfold bandSeed logBudget logSize
  have identity : peakMoment p (u t) = mass (peakWeight p (u t)) := by
    simp only [peakMoment,mass,peakWeight,norm_smul,
      Real.norm_of_nonneg (pow_nonneg (frequency_nonneg _) p)]
  rw [identity]
  linarith only [init,bal,paid]

/-- A reverse comparison. The projected initial discrepancy and integrated
forcing difference are controlled by the fine path and the initial data. -/
theorem peak_seed (cut : LogCut N t Z u f) (data : PhysicalData Z) (p : ℕ) (hk : 0 < K) (nested : K ≤ N)
    (ht : 0 ≤ t) (cap : ∀ s ∈ Icc (0:ℝ) t, logSize u s ≤ L) :
    K^p * bandSeed N K t Z u ≤
      2 * peakMoment p (inverseWeight Z) + peakFactor p * L^p * logBudget u t := by
  exact (le_add_of_nonneg_left (peak_moment_nonneg p (u t))).trans
    (peak_retained cut data p hk nested ht cap)

end PeriodicFlow
