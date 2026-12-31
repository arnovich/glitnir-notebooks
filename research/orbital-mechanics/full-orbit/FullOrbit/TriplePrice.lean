import FullOrbit.LambdaBridge
import FullOrbit.ReflectCharge
import FullOrbit.TripleGoals

/-! The table uses an affine combination of total loss and a weighted
angular lag. The first coefficient is strictly positive in every row. -/

noncomputable section
namespace FullOrbit.Triple
open Real Set MeasureTheory FilterGoals TripleGoals

variable {L d w z j x : ℝ} {X Y : Arc L}

/-- Numerical restrictions shared by the ten rows. -/
structure Window (d w z : ℝ) : Prop where
  tangent : 1 ≤ w
  upper : w^3 ≤ 11
  width : 0 ≤ z
  lower : 6/100 ≤ price d w z

def raw (w z x : ℝ) := w^3*lag x - (w^3-1)*lag (max (x-z) 0)

def rate (d w z j x : ℝ) := j/100 + (100-j)/(100*price d w z)*raw w z x

def debit (w z x : ℝ) := if x ≤ z then 0 else tailCost w z x

lemma continuous_rate (d w z j : ℝ) : Continuous (rate d w z j) := by
  unfold rate raw lag
  fun_prop

lemma cube (h : Window d w z) : 1 ≤ w^3 := one_le_pow₀ h.tangent

lemma price_pos (h : Window d w z) : 0 < price d w z :=
  lt_of_lt_of_le (by norm_num) h.lower

lemma raw_nn (h : Window d w z) (hx : 0 ≤ x) : 0 ≤ raw w z x := by
  have hh : max (x-z) 0 ≤ x := max_le (sub_le_self _ h.width) hx
  have hm := mul_le_mul_of_nonneg_left (Table.lag_mono hh) (sub_nonneg.mpr (cube h))
  unfold raw
  linarith only [hm, Table.lag_nn hx]

lemma rate_nn (h : Window d w z) (hj : j ∈ Icc 35 100) (hx : 0 ≤ x) :
    0 ≤ rate d w z j x := by
  have := raw_nn h hx
  have := price_pos h
  have := sub_nonneg.mpr hj.2
  have := show 0 ≤ j by linarith [hj.1]
  unfold rate
  positivity

lemma scaled (h : Window d w z) (j x : ℝ) : 100*price d w z*rate d w z j x =
    j*price d w z+(100-j)*raw w z x := by
  have := price_pos h
  unfold rate
  field_simp

lemma budget (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Icc 0 L)
    (h : Window d w z) (hj : j ∈ Icc 35 100) :
    Reflect.cost (m X Y) (fun s => rate d w z j (d-s)) d < 1 := by
  have cp := price_pos h
  have ha : 0 < j/100 := by linarith [hj.1]
  have hb : 0 ≤ (100-j)/(100*price d w z) :=
    div_nonneg (sub_nonneg.mpr hj.2) (by positivity)
  have he : (∫ s in (0:ℝ)..d, raw w z (d-s)*deriv (m X Y) s) ≤ price d w z := by
    refine (Budget.weighted hm hx hy hd h.width h.tangent).trans ?_
    unfold price gap
    linarith only [pi_lt_d4]
  have hi := Budget.truncated hm hd
  have cr : Continuous (fun s => raw w z (d-s)) := by unfold raw lag; fun_prop
  have ir := hi.continuousOn_mul cr.continuousOn
  calc
    _ = j/100*(∫ s in (0:ℝ)..d, deriv (m X Y) s) +
        (100-j)/(100*price d w z)*(∫ s in (0:ℝ)..d, raw w z (d-s)*deriv (m X Y) s) := by
      rw [Reflect.cost,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi.const_mul _) (ir.const_mul _)]
      exact intervalIntegral.integral_congr (fun _ _ => by unfold rate; ring)
    _ < j/100*1 + (100-j)/(100*price d w z)*price d w z :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Budget.total hm hd) ha)
        (mul_le_mul_of_nonneg_left he hb)
    _ = 1 := by field_simp; ring

private lemma debit_bounds (E : Taylor) (h : Window d w z)
    (hx : x ∈ Icc 0 (6284/1000:ℝ)) :
    (w^3-1)*lag (max (x-z) 0) ≤ debit w z x ∧
    debit w z x ≤ (w^3-1)*lag (max (x-z) 0) + (w^3-1)*(2*err) := by
  have hn := sub_nonneg.mpr (cube h)
  rcases le_or_gt x z with he|he
  · rw [debit,ite_eq_left he,max_eq_right (sub_nonpos.mpr he)]
    simp only [lag,sin_zero,sub_self,mul_zero,zero_add,le_refl,true_and]
    unfold err
    positivity
  have hy : x-z ∈ Icc 0 (6284/1000:ℝ) :=
    ⟨sub_nonneg.mpr he.le,(sub_le_self _ h.width).trans hx.2⟩
  rw [debit,ite_eq_right he.not_ge,max_eq_left hy.1,tailCost]
  exact ⟨mul_le_mul_of_nonneg_left (Table.lag_ub E hy) hn,
    by rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hn; linarith only [Table.lag_lb E hy]⟩

lemma weight_bounds (E : Taylor) (h : Window d w z) (hj : j ∈ Icc 35 100)
    (hx : x ∈ Icc 0 (6284/1000:ℝ)) :
    0 ≤ weight d w z x j (debit w z x) ∧
    weight d w z x j (debit w z x) ≤ 100*price d w z*rate d w z j x := by
  obtain ⟨dl,du⟩ := debit_bounds E h hx
  have hc := zero_le_one.trans (cube h)
  have hk := sub_nonneg.mpr hj.2
  rw [scaled h]
  unfold weight
  constructor
  · have hh : -(22/1000:ℝ) ≤ w^3*(impulse x-err)-debit w z x := by
      have hh := raw_nn h hx.1
      unfold raw at hh
      have hl := mul_le_mul_of_nonneg_left (Table.lag_error E hx) hc
      unfold err at *
      linarith only [hl,du,hh,h.upper]
    have h₁ := mul_le_mul hj.1 h.lower (by norm_num) (by linarith [hj.1])
    have h₂ := mul_le_mul_of_nonneg_left hh hk
    linarith only [h₁,h₂,hj.1]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (Table.lag_lb E hx) hc) dl) hk)

end FullOrbit.Triple
