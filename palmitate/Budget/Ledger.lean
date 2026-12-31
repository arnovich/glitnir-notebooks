module

public import Budget.Projection

/-!
# Acyl-chain accounting with a variable free donor

Count the part of free 16-CoA left after all additions have been
subtracted. This coordinate is continuous even at donor jumps.
We integrate linear observations of the model vector field. There is
no differentiability assumption on cumulative additions.
-/

@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Reserve Species Turnover Set MeasureTheory

/-- Conversion removes one molecule from LPA plus PA.
PlsB is the only input to that sum. -/
theorem first_rate {x : X} {D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) :
    -gross x ≤ system_variant 0 D (group lpa + group pa) x := by
  have p := (variant_regular (gamma := 0) le_rfl hD).project
  rw [← p, total_add, p, p, variant_unchanged _ _ _ _ (by simp [group, coord]),
    variant_unchanged _ _ _ _ (by simp [group, coord]), drift_L D 0, drift_P D 0]
  have hb : 0 ≤ (view D x 0).B :=
    mul_nonneg (feedback_nonnegative hx)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ => hx (b i))
  have hg : gross x = (view D x 0).J := rfl
  linarith only [hb,hg]

/-- With ACC_FabD off, any elongation beyond length 16 is an
additional cost. Unsaturated acyl-CoA dissociations can only lower
net association relative to that of 16-CoA alone. -/
theorem cost_rate (D : ℝ) {x : X} (hx : 0 ≤ x) :
    system_variant 0 D (costWeight 1 7) x - 7 * net16 D x ≤ (-14) * gross x := by
  have h : accColumn (costWeight 1 7) x = acc x := by
    simp [accColumn, step, costWeight]
  rw [variant_zero,cost_seven,h]
  linarith only [external_le_net16 D hx,beyond16_nonneg hx]

variable {B : ℝ → ℝ} {D T : ℝ} {x : X} {y : ℝ → Y}

theorem Run.integrable_gross (k : Budget.Run B D x T y) :
    IntervalIntegrable (fun s => gross (pools y s)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le k.plan.horizon]
  apply ContinuousOn.integrableOn_Icc
  intro s hs
  have hp : ContinuousOn (pools y) (Icc 0 T) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mp k.eqn.continuous (some i)
  have hc : ContDiffAt ℝ 1 gross (pools y s) := by
    apply ContDiffAt.sum
    intro i _
    have hu := smooth_coord (pa i) (pools y s)
    exact contDiffAt_const.mul (hu.fun_div (contDiffAt_const.add hu)
      (add_pos_of_pos_of_nonneg (by norm_num) (k.nonneg hs _)).ne')
  exact hc.continuousAt.comp_continuousWithinAt (hp s hs)

/-- Integrated first transfer is nonnegative. Gross production may
draw down the LPA plus PA stock by at most the amount produced. -/
theorem Run.first_transfer (k : Budget.Run B D x T y) :
    (warm x).L + (warm x).P ≤
      (warm (pools y T)).L + (warm (pools y T)).P + produced (pools y) T := by
  let w := group lpa + group pa
  have hh := intervalIntegral.integral_mono_on k.plan.horizon
    k.integrable_gross.neg (k.integrable 0 w) (by
      intro s hs
      simp only [zero_mul, sub_zero]
      exact first_rate (k.nonneg hs) (k.free_nonneg hs))
  simp only [Pi.neg_apply] at hh
  rw [← k.project 0 w (right_mem_Icc.mpr k.plan.horizon), intervalIntegral.integral_neg] at hh
  simp only [w,total_add,total_group,zero_mul,zero_add] at hh
  change -produced (pools y) T ≤ (warm (pools y T)).L + (warm (pools y T)).P -
    ((warm x).L + (warm x).P) at hh
  linarith only [hh]

/-- Every PA conversion consumes fourteen units. One donor supplies
at most seven units. The free donor left at the end is deducted. -/
theorem Run.budget (k : Budget.Run B D x T y) :
    Z₇ (pools y T) + 14 * produced (pools y) T ≤
      Z₇ x + 7 * (D + B T - free B y T) := by
  have hh := intervalIntegral.integral_mono_on k.plan.horizon
    (k.integrable 7 (costWeight 1 7)) (k.integrable_gross.const_mul (-14))
    (fun s hs => cost_rate _ (k.nonneg hs))
  rw [← k.project _ _ (right_mem_Icc.mpr k.plan.horizon),
    intervalIntegral.integral_const_mul] at hh
  unfold Z₇ produced free
  linarith only [hh]

variable {κ : ℝ} {pre z : ℝ → X}

theorem initial_inventory (h : Change κ pre z) :
    Z₇ (pre 8000) ≤ 7 * (50.00001 + (warm (pre 8000)).L + 2 * (warm (pre 8000)).P) :=
  h.before.pre_cost_bound h.initial (by norm_num : (8000 : ℝ) ∈ Icc 0 8000)
    (by norm_num) (by norm_num)

/-- A gross production cap retaining both precursor pools at the switch. -/
theorem Run.cost (k : Budget.Run B D (pre 8000) T y) (h : Change κ pre z) :
    2 * produced (pools y) T ≤ 50.00001 + (warm (pre 8000)).L +
      2 * (warm (pre 8000)).P + (D + B T - free B y T) := by
  have hn : 0 ≤ Z₇ (pools y T) :=
    cost_nonneg (by norm_num) (by norm_num) (k.nonneg (right_mem_Icc.mpr k.plan.horizon))
  linarith only [initial_inventory h,hn,k.budget]

/-- Both the single-chain and two-chain bounds apply at the actual
net donor use. They retain the same event PA as the fixed reference. -/
theorem Run.constraints (k : Budget.Run B D (pre 8000) T y) (h : Change κ pre z) :
    SupplyReader.Constraints (warm (pre 8000)).P (produced (pools y) T) (produced z 600)
      (D + B T - free B y T) := by
  obtain ⟨hp,hc⟩ := SupplyReader.initial_cost h
  have hy := k.nonneg (right_mem_Icc.mpr k.plan.horizon)
  refine ⟨SupplyReader.held_credit h, h.production.1, hp, ?_, ?_⟩
  · have hl : 7 * ((warm (pools y T)).L + (warm (pools y T)).P) ≤ Z₇ (pools y T) :=
      Z₇_lower hy
    linarith only [k.first_transfer,k.budget,initial_inventory h,hl]
  · have hl : 0 ≤ Z₇ (pools y T) := cost_nonneg (by norm_num) (by norm_num) hy
    linarith only [k.budget,hc,hl]

/-- Any loss of free donor through binding can reappear through
dissociation. Products transferred off the enzymes do not return. -/
theorem loaded_rate (D : ℝ) {a : X} (ha : 0 ≤ a) :
    system_variant 0 D (chargeWeight 0 0 0 1) a - 1 * net16 D a ≤ 0 := by
  rw [variant_unchanged _ _ _ _ rfl, system,
    upstream_zero _ _ (by intro i hi; cases i <;> first | exact hi.elim | rfl),
    downstream_charges]
  have hb : 0 ≤ coaB a := add_nonneg (ha _) (ha _)
  have hc : 0 ≤ coaC a := add_nonneg (add_nonneg (ha _) (ha _)) (ha _)
  have he := external_le_net16 D ha
  unfold externalRate at he
  unfold coaNet
  linarith only [he,mul_nonneg (feedback_nonnegative ha) hb,mul_nonneg (transferRate_nonneg ha) hc]

/-- At the event all acyl-CoA complexes are empty. In particular,
net use is nonnegative despite possible sign changes of the rate. -/
theorem Run.net_nonneg (k : Budget.Run B D (pre 8000) T y) (h : Change κ pre z) :
    0 ≤ D + B T - free B y T := by
  have ht := right_mem_Icc.mpr k.plan.horizon
  have hd := k.project 1 (chargeWeight 0 0 0 1) ht
  have hb := hd.trans_le (intervalIntegral.integral_mono_on k.plan.horizon
    (k.integrable 1 (chargeWeight 0 0 0 1)) (intervalIntegrable_const (c := (0 : ℝ)))
    (fun s hs => loaded_rate _ (k.nonneg hs)))
  rw [intervalIntegral.integral_zero] at hb
  have hc := h.before.noCoA h.initial (by norm_num : (8000:ℝ) ∈ Icc 0 8000)
  simp only [total_charge,coaB,coaC,hc.b4,hc.b5,hc.c4,hc.c5,hc.c6] at hb
  have hn (i : Species) : 0 ≤ pools y T i := k.nonneg ht _
  unfold free
  linarith only [hb,hn (b 4),hn (b 5),hn (c 4),hn (c 5),hn (c 6)]

end Budget
