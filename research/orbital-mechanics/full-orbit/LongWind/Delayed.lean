import LongWind.Intervals

/-! Relate the max-min parameterization used for short windows to the
arbitrary ordered switch times used here. -/

noncomputable section
namespace LongWind
open Set Real

def delayed (F Q d a b t : ℝ) :=
  max (min a (F*max (t-d) 0)) (min Q (F*max (t-d) 0-b))

variable {T F Q d a b x : ℝ}

lemma shifted (hf : 0 < F) (hx : 0 ≤ x) (t d : ℝ) :
    F*hinge (d+x/F) t = max (F*hinge d t-x) 0 := by
  rw [hinge,hinge,mul_max_of_nonneg _ _ hf.le,mul_zero,
    show F*(t-(d+x/F)) = F*(t-d)-x by field_simp; ring]
  rcases le_total d t with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
  rw [max_eq_right (sub_nonpos.mpr h),mul_zero,
    max_eq_right (show F*(t-d)-x ≤ 0 by
      linarith [mul_nonpos_of_nonneg_of_nonpos hf.le (sub_nonpos.mpr h)]),
    max_eq_right (by linarith)]

lemma activation (ha : a ∈ Icc 0 Q) (hb : 0 ≤ b) (x : ℝ) :
    x-max (x-a) 0 + (max (x-(a+b)) 0-max (x-(Q+b)) 0) = max (min a x) (min Q (x-b)) := by
  rcases le_total x a with h|h
  · rw [min_eq_right h,max_eq_left (min_le_of_right_le (by linarith)),
      max_eq_right (sub_nonpos.mpr h),
      max_eq_right (show x-(a+b) ≤ 0 by linarith),
      max_eq_right (show x-(Q+b) ≤ 0 by linarith [ha.2])]
    ring
  rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  rcases le_total x (a+b) with h₁|h₁
  · rw [max_eq_left (show min Q (x-b) ≤ a from min_le_of_right_le (by linarith)),
      max_eq_right (sub_nonpos.mpr h₁),max_eq_right (show x-(Q+b) ≤ 0 by linarith [ha.2])]
    ring
  rw [max_eq_left (sub_nonneg.mpr h₁),max_eq_right (le_min ha.2 (by linarith))]
  rcases le_total x (Q+b) with h₂|h₂
  · rw [min_eq_right (show x-b ≤ Q by linarith),max_eq_right (sub_nonpos.mpr h₂)]
    ring
  rw [min_eq_left (show Q ≤ x-b by linarith),max_eq_left (sub_nonneg.mpr h₂)]
  ring

/-- Initial wait d, first loss a, idle capacity b, and total loss Q. -/
theorem delayed_intervals (hf : 0 < F) (hd : d ∈ Icc 0 T)
    (ha : a ∈ Icc 0 Q) (hb : b ∈ Icc 0 (F*(T-d)-Q)) :
    Pulses T F (delayed F Q d a b) ∧ delayed F Q d a b T = Q := by
  have ht : Times T d (d+a/F) (d+(a+b)/F) (d+(Q+b)/F) := by
    refine ⟨hd.1,le_add_of_nonneg_right (div_nonneg ha.1 hf.le),?_,?_,?_⟩
    · exact add_le_add_right (div_le_div_of_nonneg_right (le_add_of_nonneg_right hb.1) hf.le) _
    · exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add_left ha.2 _) hf.le) _
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hf]
    linarith [hb.2]
  constructor
  · refine ⟨_,_,_,_,ht,?_⟩
    intro t _
    rw [program,zero_mul,zero_add,active,mul_add,mul_sub,mul_sub,shifted hf ha.1,
      shifted hf (add_nonneg ha.1 hb.1),shifted hf (add_nonneg (ha.1.trans ha.2) hb.1),
      activation ha hb.1]
    rfl
  rw [delayed,max_eq_left (sub_nonneg.mpr hd.2),
    min_eq_left (show Q ≤ F*(T-d)-b by linarith [hb.2])]
  exact max_eq_right (min_le_of_left_le ha.2)

end LongWind
