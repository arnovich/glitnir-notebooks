import FullOrbit.BudgetLag
import FullOrbit.FilterGoals
import FullOrbit.LambdaSmall

/-! Admissible weights for all rows of the two-double-zero table. -/
noncomputable section
namespace FullOrbit.Table
open Set Real MeasureTheory FilterGoals Lambda

variable {L d l a : ℝ} {X Y : Arc L}

def deficit (d : ℝ) := 2*π-d
def raw (l : ℝ) := 250*lag l - 196*lag (max (l-1) 0)
def blend (d a l : ℝ) := (1-a) + a * (raw l / cost d)
def finalWeight (d l : ℝ) := 2*lag l / deficit d

lemma deficit_pos (hd : d < 2*π) : 0 < deficit d := sub_pos.mpr hd
lemma deficit_le (d : ℝ) : deficit d ≤ gap d := by
  unfold deficit gap
  linarith [pi_lt_d4]

lemma gap_pos (hd : d < 2*π) : 0 < gap d := (deficit_pos hd).trans_le (deficit_le _)
lemma cost_pos (hd : d < 2*π) : 0 < cost d := by
  unfold cost
  linarith [gap_pos hd]

lemma lag_mono : Monotone lag := by
  have hd (x : ℝ) : HasDerivAt lag (ker x) x := by
    have h := hasDerivAt_id' x
    exact h.sub (Real.hasDerivAt_sin x)
  apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  exact ker_nn x

lemma raw_nonneg (hl : 0 ≤ l) : 0 ≤ raw l := by
  have hh : max (l-1) 0 ≤ l := max_le (by linarith) hl
  have hn : 0 ≤ lag l := sub_nonneg.mpr (Real.sin_le hl)
  unfold raw
  linarith only [hn,lag_mono hh]

lemma one_weight (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hd : d ∈ Ioc 0 L) : Weight X Y d (fun _ => 1) := by
  refine ⟨fun _ _ => zero_le_one, ?_, ?_⟩
  · simpa only [one_mul] using Budget.truncated hm (Ioc_subset_Icc_self hd)
  simpa only [one_mul] using (Budget.total hm (Ioc_subset_Icc_self hd)).le

lemma blend_weight (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (ht : d < 2*π) (ha : a ∈ Icc (0:ℝ) 1) :
    Weight X Y d (blend d a) := by
  have hc := cost_pos ht
  have hn := ha.1
  have hp := sub_nonneg.mpr ha.2
  have h := Ioc_subset_Icc_self hd
  have hi := Budget.truncated hm h
  have cr : Continuous (fun s => raw (d-s)) := by unfold raw lag; fun_prop
  have ir := hi.continuousOn_mul cr.continuousOn
  have hw : (∫ s in (0:ℝ)..d, raw (d-s)*deriv (m X Y) s) ≤ cost d := by
    have hw := Budget.weighted hm hx hy h (show (0:ℝ) ≤ 1 by norm_num)
      (show 1 ≤ (5:ℝ)/3 by norm_num)
    have hw' := mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 54 by norm_num)
    rw [← intervalIntegral.integral_const_mul] at hw'
    apply le_trans _ (hw'.trans (show (54:ℝ)*(((2*π-d)+1*
      (1+2*((5:ℝ)/3)^3-3*((5:ℝ)/3)^2))/2) ≤ cost d by
      unfold cost gap; linarith only [pi_lt_d4]))
    exact le_of_eq (intervalIntegral.integral_congr (fun _ _ => by unfold raw; ring))
  refine ⟨?_,?_,?_⟩
  · intro l hl
    have := raw_nonneg hl.1.le
    unfold blend
    positivity
  · have c : Continuous (fun s => blend d a (d-s)) := by unfold blend raw lag; fun_prop
    exact hi.continuousOn_mul c.continuousOn
  calc
    _ = (1-a)*(∫ s in (0:ℝ)..d, deriv (m X Y) s) +
        a/cost d*(∫ s in (0:ℝ)..d, raw (d-s)*deriv (m X Y) s) := by
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi.const_mul _) (ir.const_mul _)]
      exact intervalIntegral.integral_congr (fun _ _ => by unfold blend; ring)
    _ ≤ (1-a)*1+a/cost d*cost d := add_le_add
      (mul_le_mul_of_nonneg_left (Budget.total hm h).le hp)
      (mul_le_mul_of_nonneg_left hw (by positivity))
    _ = 1 := by rw [div_mul_cancel₀ _ hc.ne']; ring

lemma final_weight (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (ht : d < 2*π) : Weight X Y d (finalWeight d) := by
  have hc := deficit_pos ht
  have h := Ioc_subset_Icc_self hd
  have hi := Budget.truncated hm h
  refine ⟨?_,?_,?_⟩
  · intro l hl
    have hn : 0 ≤ lag l := sub_nonneg.mpr (Real.sin_le hl.1.le)
    unfold finalWeight
    positivity
  · have c : Continuous (fun s => finalWeight d (d-s)) := by unfold finalWeight lag; fun_prop
    exact hi.continuousOn_mul c.continuousOn
  have hw := Budget.weighted hm hx hy h (le_refl (0:ℝ)) (le_refl (1:ℝ))
  simp only [one_pow,one_mul,sub_self,zero_mul,sub_zero,add_zero] at hw
  change _ ≤ deficit d/2 at hw
  calc
    _ = 2/deficit d * (∫ s in (0:ℝ)..d, lag (d-s)*deriv (m X Y) s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun _ _ => by unfold finalWeight; ring)
    _ ≤ 2/deficit d * (deficit d/2) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 1 := by field_simp

end FullOrbit.Table
