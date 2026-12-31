module

public import Bridge.SourceOff
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# What remains of fatty acid synthesis ten seconds after ACC stops?

Switching off ACC_FabD does not instantaneously remove malonyl-ACP.
Every initiation and elongation consumes exactly one unit of this pool.
The FabH rate alone gives a nonlinear decay estimate valid from any
allocation of the initial carrier inventory.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

/-- All 13 modelled malonyl-consuming rates. -/
def fabTotal (x : X) :=
  initiation x +
  elongation a4 0.33 x + elongation a6 0.86 x + elongation a8 0.97 x +
  elongation a10 0.97 x + elongation a12 1 x + elongation a14 0.3 x + elongation a16 0.02 x +
  elongation a10 (0.97 * ratio) x + elongation u12 1 x + elongation u14 0.3 x +
  elongation u16 0.15 x + elongation u18 0.01 x

theorem fabTotal_lower {x : X} (hx : 0 ≤ x) : initiation x ≤ fabTotal x := by
  unfold fabTotal
  repeat' refine le_add_of_le_of_nonneg ?_ ((elongation_rate _ (by norm_num [ratio])).nonneg x hx)
  exact le_rfl

theorem fabH_fixed (d : ℝ) (x : X) : system d (coord fabH) x = 0 := by
  rw [no_upstream]
  · simp [coord]
  · intro i
    cases i <;> simp [upstreamSpecies, coord]

theorem mal_off (d : ℝ) (x : X) : system_variant 0 d (coord mal) x = -fabTotal x := by
  have hb (i : Fin 6) : bind (siteB i) freeB (b i) d (coord mal) x = 0 := by
    rw [bind_value]
    fin_cases i <;> simp [siteB, Origin.substrates, coord]
  have hc (i : Fin 7) : bind (siteC i) freeC (c i) d (coord mal) x = 0 := by
    rw [bind_value]
    fin_cases i <;> simp [siteC, Origin.substrates, coord]
  have hr (o : Origin) : (o.returns.map (coord mal)).sum = 0 := by
    cases o <;> simp [Origin.returns, coord]
  have hd : downstream d (coord mal) x = 0 := by
    simp only [downstream, hb, hc, transferB, transferC, makePL, dilute, step,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr]
    simp [coord]
  rw [variant_zero, system, hd]
  simp [upstream, accColumn, fabTotal, elongate, step, coord]
  ring

theorem mal_le_carrier {x : X} (hx : 0 ≤ x) : x mal ≤ carrier x := by
  have wp (i : Species) : 0 ≤ chargeWeight 1 1 1 0 i := by
    cases i
    case b i => fin_cases i <;> norm_num [chargeWeight]
    case c i => fin_cases i <;> norm_num [chargeWeight]
    all_goals norm_num [chargeWeight]
  have h : chargeWeight 1 1 1 0 mal * x mal ≤ total (chargeWeight 1 1 1 0) x :=
    Finset.single_le_sum (f := fun i => chargeWeight 1 1 1 0 i * x i)
      (fun i _ => mul_nonneg (wp i) (hx i)) (Finset.mem_univ mal)
  rw [total_charge] at h
  simpa [chargeWeight, carrier] using h

/-- The factor 2 + M clears the Michaelis denominator of FabH. -/
theorem initiation_scale {x : X} (hx : 0 ≤ x) (hh : x fabH = start fabH) :
    7.86 * x mal ≤ initiation x * (2 + x mal) ∧ initiation x ≤ 4 * x mal := by
  have hm : 0 ≤ x mal := hx mal
  have ha : 0 < 10 + acetyl := by norm_num [acetyl]
  have hd : 0 < 2 + x mal := by positivity
  have hs : initiation x * (2 + x mal) =
      (start fabH * 5 * acetyl / (10 + acetyl)) * x mal := by
    rw [initiation, bi, hh, show 10 * 2 + acetyl * 2 + x mal * 10 + acetyl * x mal =
      (10 + acetyl) * (2 + x mal) by ring]
    field_simp
  constructor
  · rw [hs]
    exact mul_le_mul_of_nonneg_right (by norm_num [start, acetyl]) hm
  · have hu : initiation x * (2 + x mal) ≤ 8 * x mal := by
      rw [hs]
      exact mul_le_mul_of_nonneg_right (by norm_num [start, acetyl]) hm
    linarith only [hu, mul_nonneg (initiation_rate.nonneg x hx) hm]

/-- Comparison for the potential M exp(M/2 + 3.93 t). Its derivative
has the sign of (2+M)M' + 7.86 M. This also applies if M reaches zero. -/
theorem mal_envelope {M q : ℝ → ℝ} {T : ℝ}
    (hM : ∀ s ∈ Icc 0 T, HasDerivWithinAt M (q s) (Icc 0 T) s)
    (hq : ∀ s ∈ Icc 0 T, q s * (2 + M s) + 7.86 * M s ≤ 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    M t * Real.exp (0.5 * M t + 3.93 * t) ≤ M 0 * Real.exp (0.5 * M 0) := by
  let f := fun s => M s * Real.exp (0.5 * M s + 3.93 * s)
  let df := fun s => 0.5 * (q s * (2 + M s) + 7.86 * M s) * Real.exp (0.5 * M s + 3.93 * s)
  have d (s) (hs : s ∈ Icc 0 T) : HasDerivWithinAt f (df s) (Icc 0 T) s := by
    have dm := hM s hs
    have de := ((dm.const_mul 0.5).fun_add ((hasDerivWithinAt_id s (Icc 0 T)).const_mul 3.93)).exp
    apply (dm.fun_mul de).congr_deriv
    simp only [df, id]
    ring
  have dh (s) (hs : s ∈ Icc 0 T) : df s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hq s hs)) (Real.exp_pos _).le
  simpa [f] using decreasing d dh t ht

theorem mal_cutoff {m M t : ℝ} (hm : 0 ≤ m) (hM : M ≤ 50.0001) (ht : 10 ≤ t)
    (h : m * Real.exp (0.5 * m + 3.93 * t) ≤ M * Real.exp (0.5 * M)) : m ≤ 0.00005 := by
  have he : 1100000 ≤ Real.exp 14 := by
    calc
      (1100000 : ℝ) ≤ (2.71 : ℝ) ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _
      _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
  have hg : Real.exp (0.5 * M) * 1100000 ≤ Real.exp (0.5 * m + 3.93 * t) := by
    apply (mul_le_mul_of_nonneg_left he (Real.exp_pos (0.5 * M)).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [ht, hM, hm]
  have hl : m * 1100000 ≤ M := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (0.5 * M))
    linarith only [mul_le_mul_of_nonneg_left hg hm, h]
  linarith only [hl, hM]

variable {d T : ℝ} {pre z : ℝ → X}

theorem VariantPhase.deriv_mal (hz : VariantPhase 0 d T z)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => z s mal) (-fabTotal (z t)) (Icc 0 T) t :=
  (hasDerivWithinAt_pi.mp (hz t ht).2 mal).congr_deriv (mal_off d (z t))

/-- The remaining integral counts malonyl-consuming reactions. It does
not count transfers of existing acyl donors onto LPA or PA. -/
theorem VariantPhase.fab_integral (hz : VariantPhase 0 d T z)
    (hd : 0 ≤ d) (s : ℝ) (hs : s ∈ Icc 0 T) :
    (∫ t in s..T, fabTotal (z t)) = z s mal - z T mal := by
  have hc : ContinuousOn (fun a => fabTotal (z a)) (Icc 0 T) := by
    intro t ht
    have hh := (variant_regular (le_refl 0) hd).smooth (coord mal) (z t) (hz t ht).1
    have hd' := hh.continuousAt.comp_continuousWithinAt (hz t ht).2.continuousWithinAt
    simpa only [Function.comp_def, mal_off, neg_neg] using
      (show ContinuousWithinAt (fun s => -system_variant 0 d (coord mal) (z s))
        (Icc 0 T) t from hd'.neg)
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => -(z u mal)) (fabTotal (z t)) (Icc 0 T) t := by
    simpa using (hz.deriv_mal t ht).fun_neg
  have ht : ContinuousOn (fun u => -(z u mal)) (Icc s T) :=
    fun t h => ((he t (hsub h)).mono hsub).continuousWithinAt
  have hu : uIcc s T ⊆ Icc 0 T := by rw [uIcc_of_le hs.2]; exact hsub
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.2 ht
    (f' := fun t => fabTotal (z t)) (fun t h =>
      (he t (hsub (Ioo_subset_Icc_self h))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ⟨le_trans hs.1 h.1.le, h.2⟩))
    (hc.mono hu).intervalIntegrable
  rw [h]
  ring

theorem VariantPhase.depleted (hz : VariantPhase 0 d T z) (hd : 0 ≤ d)
    (hh : z 0 fabH = start fabH) (hm : z 0 mal ≤ 50.0001)
    (t : ℝ) (ht : t ∈ Icc 10 T) :
    z t mal ≤ 0.00005 ∧ initiation (z t) ≤ 0.0002 ∧
      (∫ u in t..T, fabTotal (z u)) ≤ 0.00005 := by
  have ht' : t ∈ Icc 0 T := ⟨le_trans (by norm_num) ht.1, ht.2⟩
  have fh (s) (hs : s ∈ Icc 0 T) : z s fabH = start fabH := by
    have he := hz.conserved le_rfl hd (coord fabH) (by simp [coord]) (fabH_fixed d) s hs
    simpa only [total_coord, hh] using he
  have hq (s) (hs : s ∈ Icc 0 T) :
      -fabTotal (z s) * (2 + z s mal) + 7.86 * z s mal ≤ 0 := by
    have hp := (hz s hs).1
    have hb := mul_le_mul_of_nonneg_right (fabTotal_lower hp)
      (add_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (show 0 ≤ z s mal from hp mal))
    linarith only [(initiation_scale hp (fh s hs)).1, hb]
  have low := mal_cutoff (m := z t mal) ((hz t ht').1 mal) hm ht.1
    (mal_envelope hz.deriv_mal hq t ht')
  refine ⟨low, ?_, ?_⟩
  · linarith only [low, (initiation_scale (hz t ht').1 (fh t ht')).2]
  · rw [hz.fab_integral hd t ht']
    exact (sub_le_self _ ((hz T (right_mem_Icc.mpr (ht'.1.trans ht'.2))).1 mal)).trans low

/-- At the deposited event time, an ACC shutdown in the model leaves
at most 0.00005 µM of cumulative initiation and elongation together
after the first ten seconds. No warm-up concentration is assumed. -/
theorem post_depletion (hp : Phase 0 8000 pre) (h0 : pre 0 = start)
    (hz : VariantPhase 0 5 600 z) (he : z 0 = pre 8000) :
    z 10 mal ≤ 0.00005 ∧ initiation (z 10) ≤ 0.0002 ∧
      (∫ t in (10 : ℝ)..600, fabTotal (z t)) ≤ 0.00005 := by
  have ht : (8000 : ℝ) ∈ Icc 0 8000 := by norm_num
  have hf := hp.conserved le_rfl (coord fabH) (fabH_fixed 0) 8000 ht
  simp only [total_coord, h0] at hf
  have hm := mal_le_carrier (hp 8000 ht).1
  rw [hp.carrier_const le_rfl ht, h0, carrier_start] at hm
  exact hz.depleted (by norm_num) (he.symm ▸ hf)
    (by rw [he]; exact hm.trans (by norm_num)) 10 (by norm_num)

end Bridge
