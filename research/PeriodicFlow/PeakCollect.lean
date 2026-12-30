import PeriodicFlow.PeakCharge
import PeriodicFlow.PeakReach
import PeriodicFlow.PeakSelect
import PeriodicFlow.PeakSum

/-! For every large enough scale there are two possibilities. Large
endpoint budgets are covered by the Hardy sum. Otherwise a fresh time
interval contributes to the sum of squared discrepancies. The time
carried by the induction prevents charging an interval twice. -/
noncomputable section
namespace PeriodicFlow
open Filter Set

private def peakPenalty (z : ℕ → ℝ → Spectrum) (T : ℝ) (D k : ℕ) :=
  (logBudget (z ((D-1)*(k+1))) T + logBudget (z ((D+1)*(k+1))) T) /
    (((D:ℝ)+1)^2 * ((k:ℝ)+1)^2)

private def peakRate (D : ℕ) := (D:ℝ)*((D:ℝ)+1)^2

variable {T : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T)

private theorem penalty_nonneg (z : ℕ → ℝ → Spectrum) (ht : 0 < T) (D k : ℕ) :
    0 ≤ peakPenalty z T D k :=
  div_nonneg (add_nonneg (intervalIntegral.integral_nonneg ht.le fun _ _ => sq_nonneg _)
    (intervalIntegral.integral_nonneg ht.le fun _ _ => sq_nonneg _)) (by positivity)

include cuts data ht

private theorem peak_advance {D : ℕ} (hd : 6 ≤ D) (ha : 0 < peakRate D) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (D+1)*(k+1) ≤ n →
      2*peakRate D*((k:ℝ)+1) < logBudget (z n) T →
      ∀ w ∈ Icc (0:ℝ) T, (∀ r ∈ Icc (0:ℝ) w, logSize (z n) r ≤ 2^(D*k)) →
      ∃ t ∈ Icc (0:ℝ) T, (∀ r ∈ Icc (0:ℝ) t, logSize (z n) r ≤ 2^(D*(k+1))) ∧
        (D:ℝ)/8 / ((k:ℝ)+1) ≤ peakPenalty z T D k +
          (secondTotal z (n+1) t - secondTotal z (n+1) w) := by
  filter_upwards [peak_select cuts data ht hd ha] with k select
  intro n hn high w mem past
  by_cases big : peakRate D*((k:ℝ)+1) ≤
      logBudget (z ((D-1)*(k+1))) T + logBudget (z ((D+1)*(k+1))) T
  · refine ⟨w,mem,fun r h => (past r h).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left D (Nat.le_succ k))),?_⟩
    rw [sub_self,add_zero,peakPenalty]
    refine le_trans ?_ (div_le_div_of_nonneg_right big (by positivity))
    unfold peakRate
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) D]
  have nn (j : ℕ) : 0 ≤ logBudget (z j) T :=
    intervalIntegral.integral_nonneg ht.le fun _ _ => sq_nonneg _
  obtain ⟨s,t,hs,st,last,cap,above,pay,close,tiny⟩ := select n hn high
    ((le_add_of_nonneg_right (nn _)).trans (le_of_not_ge big))
    ((le_add_of_nonneg_left (nn _)).trans (le_of_not_ge big))
  have ws : w ≤ s := le_of_not_gt fun h => above.not_ge (past s ⟨hs,h.le⟩)
  refine ⟨t,⟨hs.trans st,last⟩,cap,?_⟩
  have cmp := peak_charge cuts hd hn hs st last pay close tiny
  have earlier := second_total_mono cuts (n+1) mem.1 ws (st.trans last)
  linarith only [cmp,earlier,penalty_nonneg z ht D k]

theorem peak_collect (fail : ¬ LogRegular Z T) (D : ℕ) (hd : 6 ≤ D) :
    ∃ P : ℕ, 0 < P ∧ ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
      (D:ℝ)/8 * Real.log ((m:ℝ)+1) ≤ C + 17 * secondTotal z (P*m+1) T := by
  have pos : 0 < D := by omega
  have ha : 0 < peakRate D := by unfold peakRate; positivity
  obtain ⟨P,hp,reach⟩ := peak_reach cuts data ht fail D ha
  obtain ⟨j,steps⟩ := eventually_atTop.mp
    ((peak_advance cuts data ht hd ha).and (peak_low hd (mass_nonneg Z) ha))
  let C := (D:ℝ)/8 * Real.log ((j:ℝ)+1)
  refine ⟨P,by omega,C + 16 * logBudget (z 1) T,?_⟩
  filter_upwards [reach,eventually_ge_atTop j] with m high hm
  let n := P*m
  have top : (D+1)*m ≤ n := Nat.mul_le_mul_right m hp
  have iter (l : ℕ) (jl : j ≤ l) (lm : l ≤ m) :
      ∃ t ∈ Icc (0:ℝ) T, (∀ r ∈ Icc (0:ℝ) t, logSize (z n) r ≤ 2^(D*l)) ∧
        (D:ℝ)/8 * Real.log ((l:ℝ)+1) ≤ C + (∑ k ∈ Finset.range l, peakPenalty z T D k) +
          secondTotal z (n+1) t := by
    induction l, jl using Nat.le_induction with
    | base =>
      refine ⟨0,left_mem_Icc.mpr ht.le,?_,?_⟩
      · intro r hr
        have eq := le_antisymm hr.2 hr.1
        rw [eq]
        have init := peak_mass ((cuts n).shorten ht.le) data (by positivity) (le_refl 0)
        simp only [logBudget,intervalIntegral.integral_same,mul_zero,add_zero] at init
        exact init.trans ((le_add_of_nonneg_right (by positivity)).trans (steps j le_rfl).2)
      · have nn := Finset.sum_nonneg (s := Finset.range j)
          (fun k _ => penalty_nonneg z ht D k)
        simpa [C,secondTotal,logBudget,bandSquare] using nn
    | succ k jk ih =>
      obtain ⟨w,mem,past,previous⟩ := ih ((Nat.le_succ k).trans lm)
      have next : (k:ℝ)+1 ≤ m := by exact_mod_cast lm
      have room := (mul_le_mul_of_nonneg_left next
        (show 0 ≤ 2*peakRate D by positivity)).trans_lt high
      obtain ⟨t,inside,cap,gain⟩ := (steps k jk).1 n
        ((Nat.mul_le_mul_left _ lm).trans top) room w mem past
      refine ⟨t,inside,cap,?_⟩
      have inc : Real.log (((k+1:ℕ):ℝ)+1) - Real.log ((k:ℝ)+1) ≤ 1/((k:ℝ)+1) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        rw [Nat.cast_succ]
        field_simp
        ring
      rw [Finset.sum_range_succ]
      have scaled := mul_le_mul_of_nonneg_left inc (by positivity : 0 ≤ (D:ℝ)/8)
      rw [← mul_div_assoc,mul_one] at scaled
      linarith only [gain,previous,scaled]
  obtain ⟨t,mem,_,bound⟩ := iter m hm le_rfl
  have sum := peak_sum cuts ht.le (by omega : 2 ≤ D) top
  have later := second_total_mono cuts (n+1) mem.1 mem.2 (le_refl T)
  change _ ≤ C + _ + 17 * secondTotal z (n+1) T
  unfold peakPenalty at bound
  linarith only [bound,sum,later]

end PeriodicFlow
