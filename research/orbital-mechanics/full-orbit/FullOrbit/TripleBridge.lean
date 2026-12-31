import FullOrbit.ReflectPair
import FullOrbit.TripleFloor
import FullOrbit.TriplePrice

/-! Transfer the two polynomial inequalities to the exact kernels.
Comparison of the lower products uses only the sign of the approximate
weight and the sign of the exact convolution. -/

noncomputable section
namespace FullOrbit.Triple
open Real Set FilterGoals TripleGoals

variable {d u v x w z r B a b : ℝ}

lemma conv_lower (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ)) :
    convolution x (-1) ≤ Reflect.conv x := by
  unfold convolution Reflect.conv
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (E.ker_error x hx)).2 hx.1,
    (abs_le.mp (E.sin_error x hx)).2]

lemma conv_upper (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ)) :
    Reflect.conv x ≤ convolution x 1 := by
  unfold convolution Reflect.conv
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (E.ker_error x hx)).1 hx.1,
    (abs_le.mp (E.sin_error x hx)).1]

private lemma ker_product {f g : ℝ} (E : Taylor) (hx : x ∈ Icc 0 (6284/1000:ℝ))
    (hf : 0 ≤ f) (hfg : f ≤ g) : 2*ker x*f ≤ 2*ceiling x*g := by
  have he : ker x ≤ ceiling x := Table.ker_ub E hx
  exact mul_le_mul (mul_le_mul_of_nonneg_left he zero_le_two) hfg hf
    (mul_nonneg zero_le_two ((ker_nn _).trans he))

private lemma difference (hd : d ≤ 6284/1000) (hu : u ∈ Icc 0 d) :
    d-u ∈ Icc 0 (6284/1000:ℝ) :=
  ⟨sub_nonneg.mpr hu.2,(sub_le_self _ hu.1).trans hd⟩

lemma reward_upper (E : Taylor) (hd : d ≤ 6284/1000) (hu : u ∈ Icc 0 d) :
    Reflect.reward d u ≤ benefit d u := by
  have hx : u ∈ Icc 0 (6284/1000:ℝ) := ⟨hu.1,hu.2.trans hd⟩
  have hy := difference hd hu
  exact sub_le_sub (ker_product E hx (Table.lag_nn hy.1) (Table.lag_ub E hy))
    (mul_le_mul_of_nonneg_left (conv_lower E hx) (by norm_num))

lemma cross_upper (E : Taylor) (hd : d ≤ 6284/1000) (hu : u ∈ Icc 0 d) (hv : v ∈ Icc u d) :
    2*ker u*(lag (d-u)*ker (v-u)+3*Reflect.conv (v-u)) ≤ cross d u v := by
  have hx := difference hd hu
  have hy := difference (hv.2.trans hd) (show u ∈ Icc 0 v from ⟨hu.1,hv.1⟩)
  have hn := Table.lag_nn hx.1
  have hl := Table.lag_ub E hx
  exact ker_product E ⟨hu.1,hu.2.trans hd⟩
    (add_nonneg (mul_nonneg hn (ker_nn _))
      (mul_nonneg (by norm_num) (Reflect.conv_nn hy.1)))
    (add_le_add (mul_le_mul hl (Table.ker_ub E hy) (ker_nn _) (hn.trans hl))
      (mul_le_mul_of_nonneg_left (conv_upper E hy) (by norm_num)))

private lemma bridge {f p c n y F P : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hn : 0 ≤ n) (hf : f ≤ F) (hp : p ≤ c*P)
    (test : 0 < p*n-c*F*y) : f < n/y*P := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ hy]
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [test,mul_le_mul_of_nonneg_right hp hn,
    mul_le_mul_of_nonneg_right hf (mul_pos hc hy).le]

lemma estimates (E : Taylor) (hd : d < 2*π)
    (h : Window d w z) (g : Split d r B) (ha : a ∈ Icc 35 100)
    (hb : b ∈ Icc 35 100) (row : Row d w z a r b B) :
    Reflect.Estimates d (rate d w z a) (rate d w z b) (radial d r B) := by
  have hc : 0 < 100*price d w z := mul_pos (by norm_num) (price_pos h)
  have hi := Table.allowed hd
  have test (u : ℝ) (hu : u ∈ Icc 0 d) (v : ℝ) (hv : v ∈ Icc u d) :
      Tests d u v w z a b (num r B u) (den d r u) (debit w z u) (debit w z v) :=
    row u hu v hv
  constructor
  · intro u hu
    have hx : u ∈ Icc 0 (6284/1000:ℝ) := ⟨hu.1,hu.2.trans hi⟩
    have hy := difference hi hu
    have h₀ : d ∈ Icc 0 (6284/1000:ℝ) := ⟨hu.1.trans hu.2,hi⟩
    obtain ⟨hn,hw⟩ := weight_bounds E h hb hx
    have hh := mul_le_mul_of_nonneg_left (conv_lower E h₀) hn
    have hh' := mul_le_mul_of_nonneg_right hw (Reflect.conv_nn h₀.1)
    rw [mul_assoc (radial d r B u),radial]
    refine bridge hc (den_pos hd g u) (num_nn hd g hu)
      (ker_product E hx (Reflect.conv_nn hy.1) (conv_upper E hy)) ?_
      (test u hu u (left_mem_Icc.mpr hu.2)).1
    rw [← mul_assoc]
    exact hh.trans hh'
  intro u hu v hv
  have hx : u ∈ Icc 0 (6284/1000:ℝ) := ⟨hu.1,hu.2.trans hi⟩
  have hy : v ∈ Icc 0 (6284/1000:ℝ) := ⟨hu.1.trans hv.1,hv.2.trans hi⟩
  have h₀ : d ∈ Icc 0 (6284/1000:ℝ) := ⟨hu.1.trans hu.2,hi⟩
  obtain ⟨hn,hw⟩ := weight_bounds E h ha hx
  obtain ⟨hn',hw'⟩ := weight_bounds E h ha hy
  have hl := mul_le_mul_of_nonneg_left (Table.lag_lb E h₀) (add_nonneg hn hn')
  have hk := mul_le_mul_of_nonneg_right (add_le_add hw hw') (Table.lag_nn h₀.1)
  have hr := mul_le_mul_of_nonneg_left
    (add_le_add (reward_upper E hi hu) (reward_upper E hi ⟨hy.1,hv.2⟩)) hc.le
  rw [radial]
  refine bridge hc (den_pos hd g u) (num_nn hd g hu) (cross_upper E hi hu hv)
    ?_ (test u hu v hv).2
  linarith only [hl,hk,hr]

end FullOrbit.Triple
