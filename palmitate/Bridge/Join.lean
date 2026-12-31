module

public import Bridge.Profiles

/-! Piecewise polynomial progress curves as functions of inventory. -/
@[expose] public section
noncomputable section
namespace Bridge

def lowS (x : ℝ) := max (lowA x) (lowB x)
def goalS (x : ℝ) := if x ≤ 2000 then lowS x else highS x
def goalU (x : ℝ) := if x ≤ 2000 then lowU x else highU x

variable {x : ℝ}

theorem joinS : lowS 2000 = highS 2000 := by norm_num [lowS, lowA, lowB, highS, scale]
theorem joinU : lowU 2000 = highU 2000 := by norm_num [lowU, highU, scale]

theorem goalS_left (h : x ≤ 2000) : goalS x = lowS x := ite_eq_left h
theorem goalU_left (h : x ≤ 2000) : goalU x = lowU x := ite_eq_left h

theorem goalS_right (h : 2000 ≤ x) : goalS x = highS x := by
  rcases h.eq_or_lt with rfl | h
  · exact (goalS_left le_rfl).trans joinS
  · exact ite_eq_right h.not_ge

theorem goalU_right (h : 2000 ≤ x) : goalU x = highU x := by
  rcases h.eq_or_lt with rfl | h
  · exact (goalU_left le_rfl).trans joinU
  · exact ite_eq_right h.not_ge

theorem goalS_continuous : Continuous goalS :=
  Continuous.if_le (f' := lowS) (g' := highS) (by unfold lowS lowA lowB; fun_prop)
    (by unfold highS scale; fun_prop) continuous_id continuous_const (fun _ h => h ▸ joinS)

theorem goalU_continuous : Continuous goalU :=
  Continuous.if_le (f' := lowU) (g' := highU) (by unfold lowU; fun_prop)
    (by unfold highU scale; fun_prop) continuous_id continuous_const (fun _ h => h ▸ joinU)

theorem lowA_deriv (t : ℝ) : HasDerivAt lowA 0.55 t := by
  apply (((hasDerivAt_id' t).const_mul 0.55).const_add (-262)).congr_deriv
  ring

theorem lowB_deriv (t : ℝ) : HasDerivAt lowB 0.955 t := by
  apply (((hasDerivAt_id' t).const_mul 0.955).const_add (-830)).congr_deriv
  ring

theorem lowU_deriv (t : ℝ) : HasDerivAt lowU (lowDu t) t := by
  have v := (hasDerivAt_id' t).div_const 1000
  apply (((((v.const_mul 0.469).add ((v.pow 2).const_mul 0.07)).add
    ((v.pow 3).const_mul 0.0265)).const_mul 1000).const_add (-241)).congr_deriv
  unfold lowDu
  ring

theorem scale_deriv (t : ℝ) : HasDerivAt scale (1/1000) t :=
  ((hasDerivAt_id' t).sub_const 2000).div_const 1000

theorem highS_deriv (t : ℝ) : HasDerivAt highS (highDs t) t := by
  have v := scale_deriv t
  have h := (((v.const_mul 1.25348).add ((v.pow 2).const_mul 3.62931)).sub
    ((v.pow 3).const_mul 23.68296)).add ((v.pow 4).const_mul 39.92412)
  have h' := ((h.add ((v.pow 5).const_mul 31.98825)).sub
    ((v.pow 6).const_mul 137.05204)).add ((v.pow 7).const_mul 94.15339)
  apply ((h'.const_mul 1000).const_add 1080).congr_deriv
  unfold highDs
  ring

theorem highU_deriv (t : ℝ) : HasDerivAt highU (highDu t) t := by
  have v := scale_deriv t
  have h := (((v.const_mul 1.18869).sub ((v.pow 2).const_mul 0.90259)).add
    ((v.pow 3).const_mul 18.59664)).sub ((v.pow 4).const_mul 97.59986)
  have h' := ((h.add ((v.pow 5).const_mul 250.28652)).sub
    ((v.pow 6).const_mul 309.33377)).add ((v.pow 7).const_mul 147.3348)
  apply ((h'.const_mul 1000).const_add 1189).congr_deriv
  unfold highDu
  ring

theorem remaining_deriv (t : ℝ) : HasDerivAt remaining (-recovery t) t := by
  have v := scale_deriv t
  have h := (((v.const_mul 0.05384).add ((v.pow 2).const_mul 0.12984)).sub
    ((v.pow 3).const_mul 0.89284)).add ((v.pow 4).const_mul 10.79818)
  have h' := (((h.sub ((v.pow 5).const_mul 50.39991)).add
    ((v.pow 6).const_mul 118.01413)).sub ((v.pow 7).const_mul 135.74934)).add
      ((v.pow 8).const_mul 61.73006)
  apply ((h'.const_mul 1000).const_sub 350).congr_deriv
  unfold recovery
  ring

theorem fraction_deriv (t : ℝ) : HasDerivAt fraction 0.00014415 t := by
  apply (((scale_deriv t).const_mul 0.14415).const_add 0.03768).congr_deriv
  ring

end Bridge
