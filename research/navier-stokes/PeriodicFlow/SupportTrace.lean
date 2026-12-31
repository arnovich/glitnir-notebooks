import PeriodicFlow.ResidualShift
import PeriodicFlow.SupportBound
import PeriodicFlow.SupportEuler

/-! A sequence of finite Euler comparisons can certify a global solution.
The retained set may change between steps. All estimates are for the same
full Fourier trajectory, with one physical solution at every output time. -/
namespace PeriodicFlow
open Set

/-- A normalized Euler step with upper bounds on its exact integrated cost
and residual. The output radius must lie strictly below one. -/
structure SupportFrame (S : Finset RefGrid) (h : ℝ) (a b : Spectrum) (x y C D : ℝ) : Prop where
  support : ∀ k ∉ S, a k = 0
  step : supportStep S h a = b
  cost : trialCost S (supportLine S a) h ≤ C
  loss : trialLoss S (supportLine S a) (supportForcing S a) h ≤ D
  advance : (x + D) * Real.exp C ≤ y
  small : y < 1

section
variable {S : Finset RefGrid} {h x y C D : ℝ} {a b : Spectrum}

theorem SupportFrame.summable (f : SupportFrame S h a b x y C D) :
    Summable fun k => ‖b k‖ := by
  rw [← f.step]
  exact summable_of_ne_finset_zero (s := S) fun k hk =>
    by rw [support_step_off _ _ _ _ hk, norm_zero]

private theorem extend_frame {w : Spectrum} {T : ℝ} {u : ℝ → Spectrum}
    (prev : Segment refDirection frequency T u) (first : u 0 = w)
    (ht : 0 ≤ T) (hh : 0 < h) (near : mass (u T - a) ≤ x)
    (f : SupportFrame S h a b x y C D) :
    ∃ z, Segment refDirection frequency (T + h) z ∧ z 0 = w ∧
      mass (z (T + h) - b) ≤ y := by
  have rapid := prev.smooth.atTime frequency_nonneg _ (right_mem_Icc.mpr ht)
  obtain ⟨p, hp, start, bound⟩ := (support_trial f.support).exists_segment rapid hh.le
    (by rwa [support_start f.support]) f.cost f.loss (f.advance.trans_lt f.small)
  have last := (bound h (right_mem_Icc.mpr hh.le)).trans f.advance
  rw [support_endpoint, f.step] at last
  rcases ht.eq_or_lt with he | pos
  · subst T
    rw [zero_add]
    exact ⟨p, hp, start.trans first, last⟩
  refine ⟨joinPath T u p, joined_segment ref_direction_unit pos hh prev hp start.symm,
    (join_left ht).trans first, ?_⟩
  rw [join_right start.symm (le_add_of_nonneg_right hh.le), add_sub_cancel_left]
  exact last

theorem SupportFrame.interval (f : SupportFrame S h a b x y C D) {T : ℝ} {u : ℝ → Spectrum}
    (ev : Evolution refDirection frequency (T + h) u) (ht : 0 ≤ T)
    (near : mass (u T - a) ≤ x) (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) :
    mass (u (T + s) - supportLine S a s) ≤ y := by
  have trial := support_trial f.support
  have cost := f.cost
  have loss := f.loss
  rw [trial.cost_eq] at cost
  rw [trial.loss_eq] at loss
  refine (residual_error_of_cost (ev.translate ht) (trial.path h) ?_ cost loss
    (f.advance.trans_lt f.small) s hs).trans f.advance
  rwa [add_zero, support_start f.support]

end

variable {n : ℕ} {S : Fin n → Finset RefGrid} {h : ℝ} {trace : Fin (n+1) → Spectrum}
  {r : Fin (n+1) → ℝ} {C D : Fin n → ℝ}

theorem support_segment {w : Spectrum} (hw : Rapid frequency w) (hh : 0 < h)
    (init : mass (w - trace 0) ≤ r 0)
    (steps : ∀ i : Fin n, SupportFrame (S i) h (trace i.castSucc) (trace i.succ)
      (r i.castSucc) (r i.succ) (C i) (D i))
    (i : Fin (n+1)) :
    ∃ u, Segment refDirection frequency (i.val * h) u ∧ u 0 = w ∧
      mass (u (i.val * h) - trace i) ≤ r i := by
  induction i using Fin.induction with
  | zero =>
    have zero : ∃ u, Segment refDirection frequency 0 u ∧ u 0 = w := by
      apply finite_restart hw le_rfl
      refine ⟨mass (velocity frequency w), mass_nonneg _, ?_⟩
      intro T u hT _ first t ht
      rw [le_antisymm (ht.2.trans hT) ht.1, first]
    obtain ⟨u, seg, first⟩ := zero
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul]
    exact ⟨u, seg, first, by rw [first]; exact init⟩
  | succ i ih =>
    obtain ⟨u, seg, first, near⟩ := ih
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact extend_frame seg first (mul_nonneg (Nat.cast_nonneg _) hh.le) hh near (steps i)

/-- A small final ball establishes global existence. Uniqueness identifies
the global flow with each certified prefix and recovers the full error bound. -/
theorem support_trace {A : Spectrum} (data : PhysicalData A) (hn : 0 < n) (hh : 0 < h)
    (init : mass (inverseWeight A - trace 0) ≤ r 0)
    (steps : ∀ i : Fin n, SupportFrame (S i) h (trace i.castSucc) (trace i.succ)
      (r i.castSucc) (r i.succ) (C i) (D i))
    (small : r (Fin.last n) + mass (trace (Fin.last n)) < 1) :
    ∃ U, ClassFlow 0 A U ∧ ∀ i : Fin n, ∀ s ∈ Icc (0:ℝ) h,
      mass (U (i.val * h + s) - supportLine (S i) (trace i.castSucc) s) ≤ r i.succ := by
  have ha : PhysicalData (inverseWeight A) := inverse_data (x := mass (inverseWeight A))
    ⟨data.rapid, data.real, data.div, data.mean, le_rfl⟩
  obtain ⟨u, seg, start, near⟩ := support_segment ha.rapid hh init steps (Fin.last n)
  have ht := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hn) hh
  have sum : Summable fun k => ‖trace (Fin.last n) k‖ := by
    let j : Fin n := ⟨n - 1, by omega⟩
    have eq : j.succ = Fin.last n := Fin.ext (by simp [j]; omega)
    rw [← eq]
    exact (steps j).summable
  have last := terminal_mass (seg.smooth.base.series _ (right_mem_Icc.mpr ht.le)) sum near small
  obtain ⟨U, hu⟩ := terminal_flow data ht seg start last
  refine ⟨U, hu, ?_⟩
  intro i
  have ti := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hh.le
  have ev := (hu.global.2.1 _ (add_nonneg ti hh.le)).evolution
    ref_direction_unit frequency_nonneg ref_length_add
  refine (steps i).interval ev ti ?_
  obtain ⟨v, hv, hv0, b⟩ := support_segment ha.rapid hh init steps i.castSucc
  have he := hu.global.2.2 _ v (hv.evolution ref_direction_unit frequency_nonneg ref_length_add)
    (by rwa [zero_add]) (right_mem_Icc.mpr ti)
  rw [← he] at b
  exact b

theorem support_solution {A : Spectrum} (data : PhysicalData A) (hn : 0 < n) (hh : 0 < h)
    (init : mass (inverseWeight A - trace 0) ≤ r 0)
    (steps : ∀ i : Fin n, SupportFrame (S i) h (trace i.castSucc) (trace i.succ)
      (r i.castSucc) (r i.succ) (C i) (D i))
    (small : r (Fin.last n) + mass (trace (Fin.last n)) < 1) :
    ∃ v p, Eternal (field A) v p ∧ ∀ i : Fin n, ∀ s ∈ Icc (0:ℝ) h, ∀ k : RefGrid,
      ‖coefficient (v (i.val * h + s)) k -
        velocity frequency (supportLine (S i) (trace i.castSucc) s) k‖ ≤ frequency k * r i.succ := by
  obtain ⟨U, hu, bound⟩ := support_trace data hn hh init steps small
  obtain ⟨v, p, sol, coeff⟩ := terminal_solution data hu
  refine ⟨v, p, sol, ?_⟩
  intro i s hs k
  have ht := add_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hh.le) hs.1
  have full := (hu.global.2.1 _ ht).smooth.base.series _ (right_mem_Icc.mpr ht)
  have line := ((support_trial (steps i).support).path h).reg.series s hs
  have diff := (full.of_norm.sub line.of_norm).norm
  have le := (diff.le_tsum k (fun _ _ => norm_nonneg _)).trans (bound i s hs)
  rw [coeff _ ht, velocity, velocity, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (frequency_nonneg _)]
  exact mul_le_mul_of_nonneg_left le (frequency_nonneg _)

theorem support_global {A : Spectrum} (data : PhysicalData A) (hn : 0 < n) (hh : 0 < h)
    (init : mass (inverseWeight A - trace 0) ≤ r 0)
    (steps : ∀ i : Fin n, SupportFrame (S i) h (trace i.castSucc) (trace i.succ)
      (r i.castSucc) (r i.succ) (C i) (D i))
    (small : r (Fin.last n) + mass (trace (Fin.last n)) < 1) :
    NoBlowup (field A) := by
  obtain ⟨v, p, sol, _⟩ := support_solution data hn hh init steps small
  exact ⟨v, p, sol⟩

end PeriodicFlow
