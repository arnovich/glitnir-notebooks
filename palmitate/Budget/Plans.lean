module

public import Budget.Unique

/-! Examples of admissible supply functions. The instantaneous input
at time zero belongs in the opening reserve. Later jumps are counted
at their times, including a possible terminal jump. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Set MeasureTheory

variable {B C : ℝ → ℝ} {D T a q : ℝ} {x : X} {y : ℝ → Y}

theorem zero_plan (ht : 0 ≤ T) : InputPlan (fun _ => 0) T :=
  ⟨ht,rfl,fun _ _ _ _ _ => le_rfl⟩

theorem InputPlan.add (h : InputPlan B T) (k : InputPlan C T) :
    InputPlan (fun t => B t + C t) T :=
  ⟨h.horizon, by simp only [h.starts,k.starts,add_zero],
    fun _ hs _ ht hab => add_le_add (h.increasing hs ht hab) (k.increasing hs ht hab)⟩

def stepAt (a q t : ℝ) := if a ≤ t then q else 0

theorem jump (ht : 0 ≤ T) (ha : 0 < a) (hq : 0 ≤ q) : InputPlan (stepAt a q) T := by
  refine ⟨ht,by simp [stepAt,ha.not_ge],?_⟩
  intro s _ t _ h
  unfold stepAt
  split_ifs with hs ht'
  · exact le_rfl
  · exact False.elim (ht' (hs.trans h))
  · exact hq
  · exact le_rfl

theorem many {ι : Type*} (I : Finset ι) (s q : ι → ℝ) (ht : 0 ≤ T)
    (hs : ∀ i, 0 < s i) (hq : ∀ i, 0 ≤ q i) :
    InputPlan (fun t => ∑ i ∈ I, stepAt (s i) (q i) t) T := by
  refine ⟨ht,Finset.sum_eq_zero (fun i _ => (jump ht (hs i) (hq i)).starts),?_⟩
  exact fun _ ha _ hb le =>
    Finset.sum_le_sum fun i _ => (jump ht (hs i) (hq i)).increasing ha hb le

/-- It suffices that the nonnegative rate be Lebesgue integrable on
the interval. No differentiability or rate ceiling is assumed. -/
theorem by_rate {q : ℝ → ℝ} (ht : 0 ≤ T) (hi : IntervalIntegrable q volume 0 T)
    (hn : ∀ s ∈ Icc 0 T, 0 ≤ q s) :
    InputPlan (fun t => ∫ s in (0:ℝ)..t, q s) T := by
  refine ⟨ht, intervalIntegral.integral_same, ?_⟩
  intro a ha b hb hab
  have int (r s : ℝ) (hr : r ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
      IntervalIntegrable q volume r s := hi.mono_set (by
    rw [uIcc_of_le ht]
    exact uIcc_subset_Icc hr hs)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (int 0 a (left_mem_Icc.mpr ht) ha) (int a b ha hb)
  have hp := intervalIntegral.integral_nonneg (μ := volume) (f := q) hab
    (fun s hs => hn s (Icc_subset_Icc ha.1 hb.2 hs))
  exact (le_add_of_nonneg_right hp).trans_eq he

end Budget
