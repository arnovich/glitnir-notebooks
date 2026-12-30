import PeriodicFlow.WeightedComparison

/-! A sequence of late budget crossings drawing a fixed amount of reserve
could all be transferred to one finer trajectory. This is impossible since
the reserve lies in (0,1] and never increases. -/
namespace PeriodicFlow
open Filter Set

variable {T ε : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}

/-- All late windows on a common linear budget prefix draw arbitrarily
little reserve. No smooth continuation to the horizon is assumed. -/
theorem weighted_tight (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (i:ℝ)/256 ≤ logBudget (z i) s → logBudget (z i) t ≤ (i:ℝ)/128 →
      weightedReserve (2^i) (z i) s - weightedReserve (2^i) (z i) t ≤ ε := by
  let R := fun i : ℕ => weightedReserve (2^i) (z i)
  by_contra! bad
  have cmp := weighted_compare data ht (show 0 < ε/4 by positivity)
  have many (m : ℕ) : ∃ l : ℕ, ∀ n ≥ l, ∃ w ∈ Icc (0:ℝ) T,
      logBudget (z n) w ≤ (l:ℝ)+1 ∧ m*ε/2 ≤ 1 - R n w := by
    induction m with
    | zero =>
      exact ⟨0,fun _ _ => ⟨0,left_mem_Icc.mpr ht, by simp [logBudget],
        by simp [R,weightedReserve,weightedMass]⟩⟩
    | succ m ih =>
      obtain ⟨l,prev⟩ := ih
      have far := tendsto_natCast_atTop_atTop.eventually_ge_atTop (256*((l:ℝ)+3))
      obtain ⟨i,⟨s,t,hs,st,last,start,finish,large⟩,compare,wide⟩ :=
        (bad.and_eventually (cmp.and far)).exists
      have li : l ≤ i := by
        exact_mod_cast (show (l:ℝ) ≤ i by linarith only [wide,Nat.cast_nonneg (α := ℝ) l])
      refine ⟨i,fun n hn => ?_⟩
      obtain ⟨w,mem,prior,sum⟩ := prev n (li.trans hn)
      have inc := weighted_budget_mono ((cuts i).shorten last) (show s ∈ Icc (0:ℝ) t from ⟨hs,st⟩)
      obtain ⟨left,err₁⟩ := compare ((cuts i).shorten (st.trans last))
        ((cuts n).shorten (st.trans last)) hs (st.trans last) hn (inc.trans finish)
      obtain ⟨right,err₂⟩ := compare ((cuts i).shorten last) ((cuts n).shorten last)
        (hs.trans st) last hn finish
      have order : w ≤ s := by
        by_contra! h
        have before := weighted_budget_mono ((cuts n).shorten mem.2)
          (show s ∈ Icc (0:ℝ) w from ⟨hs,h.le⟩)
        linarith only [prior,wide,(abs_lt.mp left).1,start,before]
      have mono : R n s ≤ R n w := weighted_reserve_anti (cuts n) mem.1 order (st.trans last)
      refine ⟨t,⟨hs.trans st,last⟩,by
        linarith only [finish,(abs_lt.mp right).2,Nat.cast_nonneg (α := ℝ) i],?_⟩
      rw [Nat.cast_succ]
      change |R n s - R i s| ≤ ε/4 at err₁
      change |R n t - R i t| ≤ ε/4 at err₂
      change ε < R i s - R i t at large
      linarith only [sum,mono,(abs_le.mp err₁).1,(abs_le.mp err₂).2,large]
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / ε)
  obtain ⟨l,h⟩ := many m
  obtain ⟨w,_,_,low⟩ := h l le_rfl
  have high : 0 < R l w := Real.exp_pos _
  linarith only [low,high,(div_lt_iff₀ he).mp hm]

end PeriodicFlow
