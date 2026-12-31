import PeriodicFlow.CrowdActive
import PeriodicFlow.CrowdBest
import PeriodicFlow.CrowdObstruction

/-! Dissipation and work after removal of the largest admissible
collection. The optimized value is continuous even at ties. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}

/-- Signed transfer above 99.25% of palinstrophy after charging the
best possible sparse family at its full absolute work. -/
def crowdResidual (N B : ℝ) (z : ℝ → Spectrum) (t : ℝ) : ℝ :=
  max 0 (residenceTransfer N z t - crowdBest N B (velocity frequency (z t)) -
    397/400 * residenceViscosity N z t)

/-- Discount for both growth of enstrophy and palinstrophy already spent. -/
def crowdSurplus (N B : ℝ) (z : ℝ → Spectrum) (t : ℝ) : ℝ :=
  let U := crowdStock (1/100) N z t
  crowdResidual N B z t / U / (1 + Real.log U)

theorem crowd_residual_cont {n : ℕ} {z g : ℝ → Spectrum} (cut : LogCut (2^n) T Z z g)
    (hb : 0 ≤ B) :
    ContinuousOn (crowdResidual (2^n) B z) (Icc 0 T) := by
  let N := (2:ℝ)^n
  have p := twice_visc_cont cut
  have r : ContinuousOn (residenceTransfer N z) (Icc 0 T) := by
    refine ((residence_cont cut).add p).congr ?_
    intro t _
    exact (sub_add_cancel _ _).symm
  have a : ContinuousOn (crowdResidual N B z) (Icc 0 T) :=
    continuousOn_const.sup ((r.sub (crowd_best_cont cut hb)).sub (continuousOn_const.mul p))
  exact a

theorem crowd_surplus_int {n : ℕ} {z g : ℝ → Spectrum} (cut : LogCut (2^n) T Z z g)
    (ht : 0 ≤ T) (hb : 0 ≤ B) :
    IntervalIntegrable (crowdSurplus (2^n) B z) volume 0 T := by
  let N := (2:ℝ)^n
  have a := crowd_residual_cont cut hb
  let U := crowdStock (1/100) N z
  have one (t : ℝ) (m : t ∈ Icc (0:ℝ) T) : 1 ≤ U t :=
    crowd_stock_one N z m.1 (by norm_num)
  have nz (t : ℝ) (m : t ∈ Icc (0:ℝ) T) : U t ≠ 0 := (zero_lt_one.trans_le (one t m)).ne'
  have c := crowd_stock_cont cut ht (1/100)
  exact ((a.div c nz).div ((continuousOn_const (c := (1:ℝ))).add (c.log nz))
    (fun t m => (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (one t m))).ne')
    ).intervalIntegrable_of_Icc ht

theorem crowd_tail (absorb : FanAbsorbRule) {n : ℕ} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) {t : ℝ} (mt : t ∈ Icc (0:ℝ) T)
    {A : Fan} (sparse : CrowdSparse (2^n) B A) :
    let V := velocity frequency (z t)
    crowdResidual (2^n) B z t ≤
      max 0 (fanAbs (2^n) (fun k q => crowdActive Z V k q ∧ ¬ A k q) V -
        99/100 * residenceViscosity (2^n) z t) := by
  intro V
  have split : fanAbs (2^n) (crowdActive Z V) V ≤ fanAbs (2^n) A V +
      fanAbs (2^n) (fun k q => crowdActive Z V k q ∧ ¬ A k q) V := by
    unfold fanAbs
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases active : crowdActive Z V k q <;> by_cases sel : A k q <;> simp [active,sel]
  apply max_le_max le_rfl
  have high := crowd_active absorb cut data mt
  dsimp only at high
  unfold V at *
  linarith only [high,split,crowd_best_le (velocity frequency (z t)) sparse]

private theorem crowd_best_charge (rule : CrowdReserveRule)
    {n : ℕ} {z g : ℝ → Spectrum} (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    {t : ℝ} (mt : t ∈ Icc (0:ℝ) T) (hb : 0 ≤ B) :
    1/100 * crowdSecond (1/100) (2^n) z t ≤
      (1/100)^2 * crowdFactor (B/(1/100)^2) * viscRate (2^n) z t +
        4 * (1/200 * crowdSurplus (2^n) B z t) := by
  let V := velocity frequency (z t)
  obtain ⟨A,sparse,best⟩ := crowd_best_exists ((2:ℝ)^n) hb V
  have cover : residenceTransfer (2^n) z t ≤ fanAbs (2^n) A V +
      (1 - 3*(1/100)/4) * residenceViscosity (2^n) z t + crowdResidual (2^n) B z t := by
    rw [best]
    unfold crowdResidual V
    apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
    exact le_of_eq (by ring)
  have load : crowdLoad (2^n) A V ≤ (1/100)^2 * (B/(1/100)^2) * crowdLog (2^n) z t + 0 := by
    have le := crowd_load_excess ((2:ℝ)^n) B A z t
    rw [crowd_excess_zero _ _ _ _ sparse.2] at le
    rw [mul_div_cancel₀ _ (by norm_num : (1/100:ℝ)^2 ≠ 0)]
    exact le
  have pay := crowd_log_residual rule cut data mt (by norm_num : (0:ℝ) < 1/100)
    sparse.1 cover (by positivity) le_rfl load
  apply pay.trans
  unfold crowdSurplus
  exact le_of_eq (by dsimp only; ring)

/-- Failure requires an unbounded integrated residual even after the
best time-varying removal and the discount by the growing stock. -/
theorem crowd_surplus_diverges (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..T, crowdSurplus (2^n) B (u n) t) atTop atTop := by
  have nn := crowd_factor_nonneg (show 0 ≤ B/(1/100)^2 by positivity)
  apply tendsto_atTop.2
  intro K
  filter_upwards [crowd_unpaid cuts data ht fail (by norm_num : (0:ℝ) < 1/100)
    (mul_nonneg (sq_nonneg (1/100:ℝ)) nn) (1/200*K)] with n high
  have big := high _ ((crowd_surplus_int (cuts n) ht.le hb).const_mul (1/200))
    (fun _ mt => crowd_best_charge rule (cuts n) data mt hb)
  rw [intervalIntegral.integral_const_mul] at big
  linarith only [big]

theorem crowd_tail_witness (absorb : FanAbsorbRule) (rule : CrowdReserveRule)
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hb : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Icc (0:ℝ) T, ∀ A : Fan, CrowdSparse (2^n) B A →
      let V := velocity frequency (u n t)
      99/100 * residenceViscosity (2^n) (u n) t <
        fanAbs (2^n) (fun k q => crowdActive Z V k q ∧ ¬ A k q) V := by
  filter_upwards [(crowd_surplus_diverges rule cuts data ht fail hb).eventually_gt_atTop 0]
    with n large
  have pos : ∃ t ∈ Icc (0:ℝ) T, 0 < crowdResidual (2^n) B (u n) t := by
    by_contra! h
    have zero := intervalIntegral.integral_mono_on ht.le (crowd_surplus_int (cuts n) ht.le hb)
      (intervalIntegrable_const (c := (0:ℝ))) (by
        intro t mt
        have one := crowd_stock_one ((2:ℝ)^n) (u n) mt.1 (by norm_num : (0:ℝ) < 1/100)
        exact div_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (h t mt) (zero_le_one.trans one))
          (add_nonneg zero_le_one (Real.log_nonneg one)))
    simp only [intervalIntegral.integral_zero] at zero
    exact large.not_ge zero
  obtain ⟨t,mt,high⟩ := pos
  refine ⟨t,mt,fun A sparse => ?_⟩
  have h := high.trans_le (crowd_tail absorb (cuts n) data mt sparse)
  exact sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))

end PeriodicFlow
