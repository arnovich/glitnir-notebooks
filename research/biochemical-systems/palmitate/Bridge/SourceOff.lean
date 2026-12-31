module

public import Bridge.Charges
public import Bridge.Trace

/-!
# Changing the ACC_FabD rate after the donor step

A nonnegative constant multiplies the ACC_FabD reaction. All 69 dynamic
species and all other rate laws are retained. The value 1 recovers the
deposited equations. The value 0 stops this one reaction and leaves the
existing carrier pool available. It does not erase stored acyl chains.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

def accColumn : System := step [acp] [mal] acc

/-- Only ACC_FabD is rescaled. The parameter d is the fixed 16-CoA level. -/
def system_variant (gamma d : ℝ) : System := fun w x =>
  system d w x + (gamma - 1) * accColumn w x

theorem variant_one (d : ℝ) : system_variant 1 d = system d := by
  funext w x
  simp [system_variant]

theorem variant_zero (d : ℝ) (w x : X) :
    system_variant 0 d w x = system d w x - accColumn w x := by
  simp [system_variant, sub_eq_add_neg]

/-- Every observable that weights ACP and malonyl-ACP equally has the
same rate expression at a given state. The trajectory can still change. -/
theorem variant_unchanged (gamma d : ℝ) (w x : X) (hw : w mal = w acp) :
    system_variant gamma d w x = system d w x := by
  simp [system_variant, accColumn, step, hw]

variable {gamma d T : ℝ} {z : ℝ → X}

/-- At zero ACP the altered rate vanishes. At zero malonyl-ACP the
initiation and elongation rates vanish and the new influx is nonnegative. -/
theorem variant_regular (hg : 0 ≤ gamma) (hd : 0 ≤ d) :
    Regular (system_variant gamma d) := by
  have hf := system_regular hd
  have hc : Regular accColumn := acc_rate.transfer [mal] le_rfl
  constructor
  · intro w x
    unfold system_variant
    rw [← hf.project w x, ← hc.project w x]
    simp only [total, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg (fun y : ℝ => (∑ i, w i * system d (coord i) x) + y) ?_
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro w x hx
    exact (hf.smooth w x hx).add (contDiffAt_const.mul (hc.smooth w x hx))
  · intro x hx i hi
    by_cases hm : i = mal
    · subst i
      have hh : upstream (coord mal) x = acc x := by
        simp [upstream, step, coord, initiation, elongate, elongation, bi, hi]
      have hp := (downstream_regular hd).inward x hx mal hi
      have hm' : accColumn (coord mal) x = acc x := by simp [accColumn, coord, step]
      rw [system_variant, system, hh, hm']
      linarith only [hp, mul_nonneg hg (acc_rate.nonneg x hx)]
    by_cases hp : i = acp
    · subst i
      simpa [system_variant, accColumn, step, acc_rate.zero x hx acp (by simp) hi] using
        hf.inward x hx acp hi
    rw [variant_unchanged gamma d _ _ (by simp [coord, hm, hp])]
    exact hf.inward x hx i hi
  · obtain ⟨K, hK, hb⟩ := hf.growth
    refine ⟨K, hK, fun x hx => ?_⟩
    rw [variant_unchanged gamma d _ _ rfl]
    exact hb x hx

def VariantPhase (gamma d T : ℝ) (z : ℝ → X) : Prop :=
  ∀ t ∈ Icc 0 T, 0 ≤ z t ∧
    HasDerivWithinAt z (field (system_variant gamma d) (z t)) (Icc 0 T) t

theorem variant_phase_one : VariantPhase 1 d T z ↔ Phase d T z := by
  rw [VariantPhase, variant_one, Phase]

theorem VariantPhase.conserved (hz : VariantPhase gamma d T z) (hg : 0 ≤ gamma) (hd : 0 ≤ d)
    (w : X) (hw : w mal = w acp) (h : ∀ x, system d w x = 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) : total w (z t) = total w (z 0) := by
  have der (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => total w (z u)) 0 (Icc 0 T) s := by
    simpa only [variant_unchanged gamma d w _ hw, h] using
      (variant_regular hg hd).deriv_total (hz s hs).2 w
  exact le_antisymm (decreasing der (fun _ _ => le_rfl) t ht)
    (neg_le_neg_iff.mp (decreasing (fun s hs => (der s hs).neg)
      (fun _ _ => by norm_num) t ht))

theorem VariantPhase.totals (hz : VariantPhase gamma d T z) (hg : 0 ≤ gamma) (hd : 0 ≤ d)
    (he : Totals (z 0)) (t : ℝ) (ht : t ∈ Icc 0 T) : Totals (z t) := by
  have bh := hz.conserved hg hd _ (by simp [coord, group]) (conserve_B d) t ht
  have ch := hz.conserved hg hd _ (by simp [coord, group]) (conserve_C d) t ht
  simp only [total_add, total_group, total_coord] at bh ch
  exact ⟨bh.trans he.B, ch.trans he.C⟩

theorem VariantPhase.carrier_const (hz : VariantPhase gamma d T z)
    (hg : 0 ≤ gamma) (hd : 0 ≤ d) (t : ℝ) (ht : t ∈ Icc 0 T) :
    carrier (z t) = carrier (z 0) := by
  have hc (x : X) : system d (chargeWeight 1 1 1 0) x = 0 := by
    rw [system, upstream_carrier _ _ (by intro i hi; cases i <;> first | exact hi.elim | rfl),
      downstream_charges]
    ring
  simpa [total_charge, carrier] using hz.conserved hg hd _ rfl hc t ht

theorem VariantPhase.deriv_produced (hz : VariantPhase gamma d T z)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (produced z) (gross (z t)) (Icc 0 T) t := by
  have hc : ContinuousOn (fun s => gross (z s)) (Icc 0 T) := by
    intro s hs
    have hg : ContDiffAt ℝ 1 gross (z s) := by
      apply ContDiffAt.sum
      intro i _
      have hp := smooth_coord (pa i) (z s)
      exact contDiffAt_const.mul (hp.fun_div (contDiffAt_const.add hp)
        (add_pos_of_pos_of_nonneg (by norm_num) ((hz s hs).1 _)).ne')
    exact hg.continuousAt.comp_continuousWithinAt (hz s hs).2.continuousWithinAt
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right _
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable

/-- The aggregate projection is valid for every constant nonnegative gain. -/
theorem VariantPhase.balance (hz : VariantPhase gamma d T z)
    (hg : 0 ≤ gamma) (hd : 0 ≤ d) (he : Totals (z 0)) :
    Balance (trace d z) (Icc 0 T) := by
  have hp := hz.totals hg hd he
  have der (t : ℝ) (ht : t ∈ Icc 0 T) {n : ℕ} (f : Fin n → Species)
      (hw : group f mal = group f acp) :
      HasDerivWithinAt (fun s => ∑ i, z s (f i)) (system d (group f) (z t)) (Icc 0 T) t := by
    simpa only [total_group, variant_unchanged gamma d (group f) _ hw] using
      (variant_regular hg hd).deriv_total (hz t ht).2 (group f)
  exact ⟨fun t ht => view_physical (hz t ht).1 hd (hp t ht) _,
    fun t ht => (der t ht b (by simp [group, coord])).congr_deriv (drift_b d _ (hp t ht)),
    fun t ht => (der t ht c (by simp [group, coord])).congr_deriv (drift_c d _ (hp t ht)),
    fun t ht => (der t ht lpa (by simp [group, coord])).congr_deriv (drift_L d _ _),
    fun t ht => (der t ht pa (by simp [group, coord])).congr_deriv (drift_P d _ _),
    fun t ht => (der t ht pl (by simp [group, coord])).congr_deriv (drift_W d _ _),
    hz.deriv_produced⟩

theorem variant_solution (hg : 0 ≤ gamma) (hd : 0 ≤ d) {x : X} (hx : 0 ≤ x)
    (he : Totals x) (hT : 0 ≤ T) :
    ∃ z, z 0 = x ∧ VariantPhase gamma d T z ∧ Balance (trace d z) (Icc 0 T) := by
  obtain ⟨z, h0, hz⟩ := (variant_regular hg hd).solution hx hT
  exact ⟨z, h0, hz, VariantPhase.balance hz hg hd (h0.symm ▸ he)⟩

theorem VariantPhase.unique (hz : VariantPhase gamma d T z)
    {y : ℝ → X} (hy : VariantPhase gamma d T y)
    (hg : 0 ≤ gamma) (hd : 0 ≤ d) (he : z 0 = y 0) : EqOn z y (Icc 0 T) :=
  (variant_regular hg hd).unique hz hy he

end Bridge
