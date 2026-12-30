import PeriodicFlow.LogRecover
import PeriodicFlow.LogReverse
import PeriodicFlow.ViscLoss
import PeriodicFlow.WeightedMoment

/-! On a compact smooth solution prefix, the Galerkin enstrophy exceeds the
corresponding partial sum of the physical Fourier enstrophy by at most O(1/N).
Constants can depend on the prefix. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

variable {N R S T C Y ε : ℝ} {Z : Spectrum} {u z g : ℝ → Spectrum}
  {v : ℝ → Wind} {p : ℝ → Scalar}

theorem similarity_error (hu : Evolution refDirection frequency R u)
    (init : u 0 = inverseWeight Z) (cut : LogCut N R Z z g) (data : PhysicalData Z)
    (hn : 0 < N) (hy : 0 ≤ Y) (cap : logBudget z R ≤ Y)
    (large : mass Z * Real.exp Y < N) (t : ℝ) (ht : t ∈ Icc (0:ℝ) R) :
    mass (u t - z t) ≤ mass Z * Real.exp Y / N := by
  have cq := log_total_cont hu cut.path (N := N)
  have ck : ContinuousOn (fun s => logSize z s ^ 2) (Icc 0 R) := cut.path.vel.total.pow 2
  have nn (s : ℝ) : 0 ≤ logTotal u z N s :=
    add_nonneg (mass_nonneg _) (div_nonneg (mass_nonneg _) hn.le)
  have start : logTotal u z N 0 ≤ mass Z / N := by
    unfold logTotal logSize
    rw [init]
    exact cut.initial data hn
  refine le_trans (le_add_of_nonneg_right
    (div_nonneg (show 0 ≤ logSize z t from mass_nonneg _) hn.le)) ?_
  rw [← div_mul_eq_mul_div]
  refine dual_barrier_on (div_nonneg (mass_nonneg _) hn.le) hy cq ck (fun s => sq_nonneg _)
    (fun s hs => (weighted_budget_mono cut hs).trans cap) start ?_ ?_ t ht
  · rw [div_mul_eq_mul_div,div_lt_one hn]
    exact large
  intro r hr guard
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hr.2
  have cb := (ck.mul cq).mono sub
  have den (s : ℝ) (hs : s ∈ Icc (0:ℝ) r) : 1 ≤ 4 - 2*logTotal u z N s := by
    linarith only [guard s hs]
  have high := intervalIntegral.integral_mono_on (μ := volume) hr.1
    ((cb.div (continuousOn_const.sub (continuousOn_const.mul (cq.mono sub)))
      (fun s hs => (zero_lt_one.trans_le (den s hs)).ne')).intervalIntegrable_of_Icc hr.1)
    (cb.intervalIntegrable_of_Icc hr.1)
    (fun s hs => div_le_self (mul_nonneg (sq_nonneg _) (nn s)) (den s hs))
  have err := log_error hu cut.path hr hn guard
  have gal := cut.balance hn r hr
  simp only [Pi.mul_apply,Pi.div_apply,Pi.sub_apply] at high
  unfold logTotal logSize at high err start ⊢
  linarith only [start,err,gal,high]

private theorem similarity_gap (hu : Evolution refDirection frequency R u)
    (cut : LogCut N R Z z g) (data : PhysicalData Z) (hn : 0 < N) (hy : 0 ≤ Y)
    (cap : logBudget z R ≤ Y) (t : ℝ) (ht : t ∈ Icc (0:ℝ) R) :
    viscRate N z t ≤ viscRate N u t +
      2 * (weightedInitial Z * Real.exp (6*Y)) * mass (u t - z t) := by
  let C := weightedInitial Z * Real.exp (6*Y)
  have hc : 0 ≤ C := mul_nonneg (zero_le_one.trans (weighted_initial_one _)) (Real.exp_pos _).le
  have ser := (hu.reg.sub cut.path.reg).series t ht
  have dd : (∑ k ∈ (log_finite N).toFinset, ‖(u t - z t) k‖) ≤ mass (u t - z t) :=
    ser.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have bd := (weighted_moment cut data hn ht hy cap).2
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left dd
    (by positivity : 0 ≤ 2*C)))
  unfold viscRate
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let a := ‖velocity frequency (z t) k‖
  let b := ‖velocity frequency (u t) k‖
  let d := ‖(u t - z t) k‖
  have fk := frequency_nonneg k
  have ha : 0 ≤ a := norm_nonneg _
  have close : a-b ≤ frequency k * d := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_sub_comm]
    refine le_trans (abs_norm_sub_norm_le _ _) ?_
    simp only [velocity,← smul_sub,norm_smul,Real.norm_of_nonneg fk,Pi.sub_apply,d,le_refl]
  have coeff : frequency k ^ 3 * a ≤ C := by
    by_cases zero : k = 0
    · simpa [zero,frequency_zero] using hc
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (lattice_gap k zero)
      (by decide : 3 ≤ 4)) ha).trans (bd k 4 (Or.inr rfl))
  change frequency k ^ 2 * a ^ 2 ≤ frequency k ^ 2 * b ^ 2 + 2*C*d
  have hd : 0 ≤ d := norm_nonneg _
  linarith only [mul_nonneg (sq_nonneg (frequency k)) (sq_nonneg (a-b)),
    mul_le_mul_of_nonneg_left close (mul_nonneg (sq_nonneg (frequency k)) ha),
    mul_le_mul_of_nonneg_right coeff hd]

/-- Every solution prefix has a uniform one-sided enstrophy error bound for
all sufficiently large real Galerkin radii, with the same initial datum. -/
theorem LogSlab.similarity_prefix (slab : LogSlab (field Z) S v p) (data : PhysicalData Z)
    (hr : 0 < R) (lt : R < S) :
    ∃ K A : ℝ, 0 ≤ K ∧ 0 ≤ A ∧ ∀ N > K, ∀ z g, LogCut N R Z z g →
      ∀ t ∈ Icc (0:ℝ) R, viscRate N z t ≤
        (∑ k ∈ (log_finite N).toFinset, frequency k ^ 2 * ‖coefficient (v t) k‖ ^ 2) + A/N := by
  obtain ⟨u,seg,init,eq⟩ := slab.recover data hr lt
  have hu := seg.evolution ref_direction_unit frequency_nonneg ref_length_add
  obtain ⟨L,bd⟩ := log_reverse data hr hu init
  let Y := max 0 L
  let B := mass Z * Real.exp Y
  let D := 2 * (weightedInitial Z * Real.exp (6*Y))
  have hy : 0 ≤ Y := le_max_left _ _
  have hb : 0 ≤ B := mul_nonneg (mass_nonneg _) (Real.exp_pos _).le
  have hd : 0 ≤ D := mul_nonneg (by norm_num)
    (mul_nonneg (zero_le_one.trans (weighted_initial_one _)) (Real.exp_pos _).le)
  refine ⟨max Y B,D*B,hy.trans (le_max_left _ _),mul_nonneg hd hb,?_⟩
  intro N high z g cut t ht
  have hn := hb.trans_lt ((le_max_right _ _).trans_lt high)
  have cap : logBudget z R ≤ Y :=
    (bd N (((le_max_right _ _).trans (le_max_left _ _)).trans_lt high) z g cut).trans
      (le_max_right _ _)
  have err := similarity_error hu init cut data hn hy cap ((le_max_right _ _).trans_lt high) t ht
  refine (similarity_gap hu cut data hn hy cap t ht).trans ?_
  unfold viscRate
  rw [eq t ht,mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left err hd)

/-- A bound on the physical Fourier enstrophy transfers with arbitrary
slack to every sufficiently fine cutoff on each fixed compact prefix. -/
theorem LogSlab.similarity_rate (slab : LogSlab (field Z) S v p) (data : PhysicalData Z)
    (hr : 0 < R) (lt : R < S) (rt : R ≤ T) (hc : 0 ≤ C) (he : 0 < ε)
    (bound : ∀ t ∈ Icc (0:ℝ) R, ∀ N > 0, (T-t) *
      (∑ k ∈ (log_finite N).toFinset, frequency k ^ 2 * ‖coefficient (v t) k‖ ^ 2)^2 ≤ C) :
    ∃ K : ℝ, ∀ N > K, ∀ z g, LogCut N R Z z g →
      ∀ t ∈ Icc (0:ℝ) R, (T-t) * viscRate N z t ^ 2 ≤ C+ε := by
  obtain ⟨K,A,hk,ha,est⟩ := slab.similarity_prefix data hr lt
  have ht := hr.trans_le rt
  let d := Real.sqrt (C+ε) - Real.sqrt C
  have hd : 0 < d := sub_pos.mpr (Real.sqrt_lt_sqrt hc (lt_add_of_pos_right _ he))
  refine ⟨max K (Real.sqrt T * A / d),?_⟩
  intro N high z g cut t mem
  have large := (le_max_left _ _).trans_lt high
  have hn := hk.trans_lt large
  let B := ∑ k ∈ (log_finite N).toFinset, frequency k ^ 2 * ‖coefficient (v t) k‖ ^ 2
  have pos := sub_nonneg.mpr (mem.2.trans rt)
  have tail : Real.sqrt (T-t) * (A/N) ≤ d := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self T mem.1))
      (div_nonneg ha hn.le)) ?_
    rw [← mul_div_assoc,div_le_iff₀ hn,mul_comm d]
    exact ((div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt high)).le
  have base : Real.sqrt (T-t) * B ≤ Real.sqrt C := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt pos,Real.sq_sqrt hc]
    exact bound t mem N hn
  have close : Real.sqrt (T-t) * viscRate N z t ≤ Real.sqrt (C+ε) := by
    refine le_trans (mul_le_mul_of_nonneg_left (est N large z g cut t mem)
      (Real.sqrt_nonneg (T-t))) ?_
    rw [mul_add]
    refine le_trans (add_le_add base tail) ?_
    unfold d
    linarith
  have square := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (visc_rate_nonneg _ _ _))
    close 2
  rw [mul_pow,Real.sq_sqrt pos,Real.sq_sqrt (add_nonneg hc he.le)] at square
  exact square

end PeriodicFlow
