import PeriodicFlow.ViscCompare
import PeriodicFlow.ViscTransfer

/-! Any sequence of well separated budget intervals with a fixed amount
of dissipation would transfer to a single fine trajectory and exceed its
initial energy. This assumes neither smooth continuation nor small data. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {Z : Spectrum} {ε : ℝ}

private theorem visc_order {N T s w : ℝ} {u f : ℝ → Spectrum} (high : LogCut N T Z u f)
    (hs : s ∈ Icc (0:ℝ) T) (hw : w ∈ Icc (0:ℝ) T)
    (lt : logBudget u w < logBudget u s) : w ≤ s := by
  by_contra! h
  exact lt.not_ge (intervalIntegral.integral_mono_interval le_rfl hs.1 h.le
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((high.path.vel.total.pow 2).mono (Icc_subset_Icc le_rfl hw.2)).intervalIntegrable_of_Icc
      hw.1))

/-- The budget threshold works simultaneously for every finite time
horizon. In the induction the fine path must cover all earlier intervals. -/
theorem visc_tight_budget (data : PhysicalData Z) (he : 0 < ε) :
    ∃ B : ℝ, ∀ (i : ℕ) (T : ℝ) (z g : ℝ → Spectrum), LogCut (2^i) T Z z g →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → B ≤ logBudget z s → logBudget z t ≤ i →
        viscLoss (2^i) z t - viscLoss (2^i) z s ≤ ε := by
  by_contra! bad
  obtain ⟨j,compare⟩ := eventually_atTop.mp (visc_compare data)
  have many (m : ℕ) : ∃ (l : ℕ) (S : ℝ), 0 ≤ S ∧ ∀ n ≥ l, ∀ T ≥ S,
      ∀ u f, LogCut (2^n) T Z u f → ∃ w ∈ Icc (0:ℝ) T,
        logBudget u w ≤ (l:ℝ)+1 ∧ m*ε/4 ≤ viscLoss (2^n) u w := by
    induction m with
    | zero =>
      exact ⟨0,0,le_rfl,fun _ _ _ ht _ _ _ => ⟨0,left_mem_Icc.mpr ht, by simp [logBudget],
        by simp [viscLoss]⟩⟩
    | succ m ih =>
      obtain ⟨l,S,hS,prev⟩ := ih
      let B := max ((l:ℝ)+3) (max (j:ℝ) (4/ε))
      obtain ⟨i,T,z,g,low,s,t,hs,st,last,start,finish,large⟩ := bad B
      have inc : logBudget z s ≤ logBudget z t :=
        intervalIntegral.integral_mono_interval le_rfl hs st
          (Eventually.of_forall fun _ => sq_nonneg _)
          (((low.path.vel.total.pow 2).mono (Icc_subset_Icc le_rfl last)).intervalIntegrable_of_Icc
            (hs.trans st))
      have bi := start.trans (inc.trans finish)
      have late : j ≤ i := by
        exact_mod_cast (le_max_left (j:ℝ) (4/ε)).trans ((le_max_right _ _).trans bi)
      have wide := (le_max_left ((l:ℝ)+3) _).trans start
      have li : l ≤ i := by
        exact_mod_cast (show (l:ℝ) ≤ i by linarith only [wide,inc,finish])
      have extra : 2 * (1/((i:ℝ)+1)) ≤ ε/2 := by
        have h := (div_le_iff₀ he).mp
          ((le_max_right (j:ℝ) (4/ε)).trans ((le_max_right _ _).trans bi))
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        linarith only [h,he]
      refine ⟨i,max S T,hS.trans (le_max_left _ _),fun n hn U hU u f high => ?_⟩
      obtain ⟨w,mem,prior,sum⟩ := prev n (li.trans hn) U ((le_max_left _ _).trans hU) u f high
      have above := last.trans ((le_max_right _ _).trans hU)
      have nest := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
      have left := (compare i late (low.shorten (st.trans last))
        (high.shorten (st.trans above)) hs nest (inc.trans finish)).1
      obtain ⟨right,err⟩ := compare i late (low.shorten last) (high.shorten above)
        (hs.trans st) nest finish
      have order := visc_order high ⟨hs,st.trans above⟩ mem
        (by linarith only [prior,wide,(abs_lt.mp left).1])
      have mono := visc_loss_mono high mem.1 order (st.trans above)
      have gain := visc_transfer low (high.shorten ((le_max_right _ _).trans hU))
        (by positivity) nest hs st last
      refine ⟨t,⟨hs.trans st,above⟩,by linarith only [finish,(abs_lt.mp right).2],?_⟩
      rw [Nat.cast_succ]
      linarith only [sum,mono,gain,extra,err,large]
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * mass Z^2 / ε)
  obtain ⟨l,S,hS,h⟩ := many m
  obtain ⟨u,f,cut⟩ := log_exists data (by positivity : (0:ℝ) < 2^l) hS
  obtain ⟨w,mem,_,low⟩ := h l le_rfl S le_rfl u f cut
  have high := visc_loss_bound cut data (by positivity) mem
  linarith only [low,high,(div_lt_iff₀ he).mp hm]

theorem visc_tight {T : ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (_ht : 0 < T) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (i:ℝ)/2 ≤ logBudget (z i) s → logBudget (z i) t ≤ i →
      viscLoss (2^i) (z i) t - viscLoss (2^i) (z i) s ≤ ε := by
  obtain ⟨B,h⟩ := visc_tight_budget data he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*B)] with i hi
  intro s t hs st last start
  exact h i T _ _ (cuts i) s t hs st last (by linarith only [hi,start])

end PeriodicFlow
