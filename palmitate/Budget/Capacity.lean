module

public import Budget.Waiting
public import Budget.Timing
public import Turnover.Pointwise

/-! A bound on how much new supply could still contribute after a
cutoff. It uses the two transfer capacities simultaneously. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Turnover Species Set MeasureTheory

variable {B : ℝ → ℝ} {D T t κ : ℝ} {x : X} {y : ℝ → Y} {pre z : ℝ → X}

theorem Run.restrict (k : Budget.Run B D x T y) (ht : t ∈ Icc 0 T) :
    Budget.Run B D x t y := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact ⟨⟨ht.1,k.plan.starts,k.plan.increasing.mono sub⟩,⟨k.eqn.continuous.mono sub,
    k.eqn.integrable.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le k.plan.horizon]; exact sub),
    fun s hs => k.eqn.integral s (sub hs)⟩,fun s hs => k.positive s (sub hs)⟩

theorem Run.conserved (k : Budget.Run B D x T y) (ht : t ∈ Icc 0 T)
    (w : X) (hw : w mal = w acp) (hr : ∀ q v, system q w v = 0) :
    total w (pools y t) = total w x := by
  have he := k.project 0 w ht
  simp only [zero_mul,zero_add,sub_zero,variant_unchanged _ _ _ _ hw,hr,
    intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he

theorem Run.totals (k : Budget.Run B D (pre 8000) T y) (h : Change κ pre z)
    (ht : t ∈ Icc 0 T) : Totals (pools y t) := by
  have h₀ := h.before.totals le_rfl (h.initial.symm ▸ start_totals) 8000 (by norm_num)
  have hb := k.conserved ht _ (by simp [coord,group]) conserve_B
  have hc := k.conserved ht _ (by simp [coord,group]) conserve_C
  simp only [total_add,total_group,total_coord] at hb hc
  exact ⟨hb.trans h₀.B,hc.trans h₀.C⟩

theorem capacity {v : State} (h : v.Physical) : v.B + v.C ≤ 20.6 := by
  have hb := (State.B_upper h (le_refl 0) h.W)
  have hc : v.C ≤ ∑ _ : Fin 4, kC * eC := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hl := h.l i
    have hu : v.l i / (km + v.l i) ≤ 1 :=
      (div_le_one (add_pos_of_pos_of_nonneg (by norm_num [km]) hl)).mpr
        (le_add_of_nonneg_left (by norm_num [km]))
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num [kC]) h.c) hu).trans
      (mul_le_mul_of_nonneg_left h.c_le (by norm_num [kC]))
  exact (add_le_add hb hc).trans (by norm_num [ki,kB,eB,kC,eC])

def pending : X := group lpa + (2:ℝ) • group pa

theorem pending_rate {a : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ x) (ht : Totals x) :
    system_variant 0 a pending x + 2 * gross x ≤ 20.6 := by
  have p := (variant_regular (gamma := 0) le_rfl ha).project
  rw [← p, pending,total_add,total_scale,p,p,
    variant_unchanged _ _ _ _ (by simp [group, coord]),
    variant_unchanged _ _ _ _ (by simp [group, coord]), drift_L a 0, drift_P a 0]
  have hg : gross x = (view a x 0).J := rfl
  linarith only [hg,capacity (view_physical hv ha ht 0)]

theorem pending_eq (v : X) : total pending v = Budget.waiting v := by
  rw [pending,total_add,total_scale,total_group,total_group]
  rfl

theorem Run.tail (k : Budget.Run B D (pre 8000) T y) (h : Change κ pre z)
    (ht : t ∈ Icc 0 T) :
    Budget.waiting (pools y T) + 2 * produced (pools y) T ≤
      Budget.waiting (pools y t) + 2 * produced (pools y) t + 20.6 * (T-t) := by
  let f (s : ℝ) := system_variant 0 (free B y s) pending (pools y s) -
    0 * net16 (free B y s) (pools y s)
  let g (s : ℝ) := 2 * gross (pools y s)
  have cut : uIcc t T ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.2,uIcc_of_le k.plan.horizon]
    exact Icc_subset_Icc_left ht.1
  have hi : IntervalIntegrable f volume t T := (k.integrable 0 pending).mono_set cut
  have hg : IntervalIntegrable g volume t T := (k.integrable_gross.const_mul 2).mono_set cut
  have he := intervalIntegral.integral_mono_on ht.2 (hi.add hg)
    (intervalIntegrable_const (c := (20.6:ℝ))) (by
      intro s hs
      have hh := Icc_subset_Icc_left ht.1 hs
      simp only [f,g,zero_mul,sub_zero]
      exact pending_rate (k.free_nonneg hh) (k.nonneg hh) (k.totals h hh))
  have hs := intervalIntegral.integral_add_adjacent_intervals
    ((k.restrict ht).integrable 0 pending) hi
  rw [← k.project 0 pending ht,← k.project 0 pending (right_mem_Icc.mpr k.plan.horizon),
    pending_eq,pending_eq,pending_eq] at hs
  have hl := intervalIntegral.integral_add_adjacent_intervals
    ((k.restrict ht).integrable_gross.const_mul 2) hg
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul (a := 0)
    (b := T)] at hl
  rw [intervalIntegral.integral_add hi hg,intervalIntegral.integral_const,smul_eq_mul] at he
  unfold produced
  linarith only [hs,hl,he]

/-- By every cutoff t, even counting the entire remaining transfer
capacity optimistically, enough donor must already have been used. -/
theorem Run.by_time {η : ℝ} (k : Budget.Run B D (pre 8000) T y) (h : Change κ pre z)
    (lo : 0 ≤ η) (hi : η ≤ 1) (target : η * produced z 600 ≤ produced (pools y) T)
    (ht : t ∈ Icc 0 T) :
    2351.04*η - 1524.00001 - 20.6*(T-t) ≤ D + B t - free B y t := by
  have hp := view_physical (k.nonneg (right_mem_Icc.mpr k.plan.horizon))
    (le_refl 0) (k.totals h (right_mem_Icc.mpr k.plan.horizon)) 0
  have hn : 0 ≤ Budget.waiting (pools y T) :=
    add_nonneg (State.L_nonneg _ hp) (mul_nonneg (by norm_num) (State.P_nonneg _ hp))
  have hs := (k.restrict ht).budget_waiting h
  have hc := k.tail h ht
  apply sub_le_iff_le_add.mpr
  apply Credit.price h _ lo hi target
  unfold waiting at *
  linarith only [hs,hc,hn]

end Budget
