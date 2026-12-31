import Sampling.Growth

/-! # Finite noisy data and a bound without an interpolation remainder

After each time t in the covered window there must be a reading no later
than min(t+h,T). This includes a reading at T. No reading at the start
or at a switch is required.
-/

namespace Sampling
open SAIF Readout Set Real
noncomputable section

/-- Two trajectories fit the same finite record within η per reading.
The window starts at a known lower bound on both switch times. -/
structure Data (X Y : ℝ → State) (s T η h : ℝ) : Prop where
  observed : ∃ S : Finset ℝ, ∃ m : ℝ → ℝ,
    (∀ t ∈ S, t ∈ Icc s T ∧ |total X t - m t| ≤ η ∧ |total Y t - m t| ≤ η) ∧
    ∀ t ∈ Icc s T, ∃ r ∈ S, t ≤ r ∧ r-t ≤ h

variable {a b s T M η h : ℝ} {X Y : ℝ → State}

namespace Data

theorem flip (D : Data X Y s T η h) : Data Y X s T η h := by
  obtain ⟨S, m, fit, cover⟩ := D.observed
  exact ⟨S, m, fun t ht => ⟨(fit t ht).1, (fit t ht).2.2, (fit t ht).2.1⟩, cover⟩

theorem single {m : ℝ} (st : s ≤ T) (gap : T-s ≤ h)
    (x : |total X T - m| ≤ η) (y : |total Y T - m| ≤ η) : Data X Y s T η h := by
  refine ⟨{T}, fun _ => m, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact ⟨⟨st, le_rfl⟩, x, y⟩
  intro t ht
  exact ⟨T, Finset.mem_singleton_self _, ht.2, by linarith [ht.1]⟩

theorem of_history (d : SharedRecord X Y T η h) : Data X Y 0 T η h := by
  obtain ⟨S, m, fit, cover⟩ := d.observed
  refine ⟨S.filter (fun t => t ∈ Icc 0 T), m, ?_, ?_⟩
  · intro t ht
    have mem := Finset.mem_filter.mp ht
    exact ⟨mem.2, fit t mem.1⟩
  intro t ht
  obtain ⟨l, _, r, hr, _, lt, tr, rt, mesh⟩ := cover t ht
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, ht.1.trans tr, rt⟩, tr, by linarith⟩

theorem next (D : Data X Y s T η h) (t : ℝ) (ht : t ∈ Icc s T) :
    ∃ r ∈ Icc s T, t ≤ r ∧ r-t ≤ h ∧ |Q X Y r| ≤ 2*η := by
  obtain ⟨S, m, fit, cover⟩ := D.observed
  obtain ⟨r, hr, tr, gap⟩ := cover t ht
  obtain ⟨time, x, y⟩ := fit r hr
  obtain ⟨xl, xu⟩ := abs_le.mp x
  obtain ⟨yl, yu⟩ := abs_le.mp y
  unfold Q
  exact ⟨r, time, tr, gap, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem last (D : Data X Y s T η h) (st : s ≤ T) : |Q X Y T| ≤ 2*η := by
  obtain ⟨r, hr, tr, _, fit⟩ := D.next T ⟨st, le_rfl⟩
  rwa [le_antisymm hr.2 tr] at fit

end Data

/-- Guaranteed remaining fraction of a positive discrepancy at
a weighted maximum, when waiting at most h for the next measurement. -/
def retained (h : ℝ) := (5 - 2*exp (4*h))/3

/-- Estimate of the continuous total difference over the whole window. -/
def budget (s T η h : ℝ) := W s (2*η / retained h) T

/-- Find a tight exponential envelope. At a contact time the sign of Q
must be nonnegative because Z is nondecreasing from a nonnegative value. -/
theorem contact (p : Pair a b X Y) (hs : s ∈ Icc 0 a)
    (st : s ≤ T) (hT : T ≤ 100) :
    ∃ M : ℝ, Envelope a b s T M X Y ∧ ∃ t ∈ Icc s T, Q X Y t = W s M t := by
  have sub : Icc s T ⊆ Icc (0 : ℝ) 100 := Icc_subset_Icc hs.1 hT
  have continuous : ContinuousOn (Q X Y) (Icc s T) := fun t ht =>
    ((total_rate_across p.hx.run (sub ht)).sub
      (total_rate_across p.hy.run (sub ht))).continuousWithinAt.mono sub
  have scaled : ContinuousOn (fun t => |Q X Y t| / exp (4*(t-s))) (Icc s T) :=
    continuous.abs.div (by fun_prop) (fun _ _ => (exp_pos _).ne')
  obtain ⟨t, ht, tight⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr st) scaled
  let M := |Q X Y t| / exp (4*(t-s))
  have env : Envelope a b s T M X Y := by
    refine ⟨p, hs, hT, div_nonneg (abs_nonneg _) (exp_pos _).le, ?_⟩
    exact fun u hu => (div_le_iff₀ (exp_pos _)).mp (tight hu)
  have active : |Q X Y t| = W s M t := (div_mul_cancel₀ _ (exp_pos _).ne').symm
  have pos := env.zNonneg t ht
  unfold Z at pos
  refine ⟨M, env, t, ht, ?_⟩
  rcases le_total 0 (Q X Y t) with plus | minus
  · rwa [abs_of_nonneg plus] at active
  rw [abs_of_nonpos minus] at active
  linarith

/-- A finite mesh controls the entire continuous history. Only the next
measurement after the contact time enters the key inequality. -/
theorem sampled_envelope (p : Pair a b X Y) (hs : s ∈ Icc 0 a)
    (st : s ≤ T) (hT : T ≤ 100) (gap : 0 < retained h) (D : Data X Y s T η h) :
    ∃ M : ℝ, Envelope a b s T M X Y ∧ W s M T ≤ budget s T η h := by
  obtain ⟨M, env, t, ht, eq⟩ := contact p hs st hT
  obtain ⟨r, hr, tr, delay, fit⟩ := D.next t ht
  have inc := env.zMono ht hr tr
  unfold Z at inc
  have growth : W s M r ≤ W s M t * exp (4*h) := by
    unfold W
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) env.nonneg
  have seen : W s M t * retained h ≤ 2*η := by
    unfold retained
    linarith only [inc, eq, growth, (abs_le.mp fit).2]
  have low : M ≤ W s M t := by
    simpa [W] using wMono s env.nonneg ht.1
  have bound := low.trans ((le_div_iff₀ gap).mpr seen)
  exact ⟨M, env, mul_le_mul_of_nonneg_right bound (exp_pos _).le⟩

end
end Sampling
