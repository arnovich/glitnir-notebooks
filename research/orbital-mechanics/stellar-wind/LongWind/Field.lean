import OrbitLoss.LocalFlow

/-!
# An auxiliary field for long observations

The same scalar slows both radial equations, so the projection estimates
still apply. Outside |y|<1 and |p|<2 the field stops. It is bounded on
the whole plane and agrees with the physical field on −1≤y≤0, |p|≤1.
-/

noncomputable section
namespace LongWind
open OrbitLoss OrbitLoss.Auxiliary Set Real Metric

def brake (p : ℝ) := max (1 - max (|p|-1) 0) 0
def rate (y p : ℝ) := speed y * brake p
def field (q : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(rate z.1 z.2)*z.2, rate z.1 z.2*(z.1+q t))

lemma brake_range (p : ℝ) : brake p ∈ Icc 0 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (le_max_right _ _)) zero_le_one⟩

lemma rate_range (y p : ℝ) : rate y p ∈ Icc 0 1 :=
  ⟨mul_nonneg (speed_bounds y).1 (brake_range p).1,
    (mul_le_of_le_one_right (speed_bounds y).1 (brake_range p).2).trans (speed_bounds y).2⟩

lemma rate_cont : Continuous (fun z : ℝ × ℝ => rate z.1 z.2) := by
  unfold rate speed brake
  fun_prop

lemma brake_lip (p u : ℝ) : |brake p - brake u| ≤ |p-u| := by
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  rw [sub_sub_sub_cancel_right]
  exact abs_abs_sub_abs_le_abs_sub _ _

lemma rate_lip {a b c d D : ℝ} (h : |a-b| ≤ D) (k : |c-d| ≤ D) :
    |rate a c - rate b d| ≤ 3*D := by
  rw [show rate a c - rate b d =
    (speed a-speed b)*brake c + speed b*(brake c-brake d) by unfold rate; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (brake_range c).1,abs_of_nonneg (speed_bounds b).1]
  linarith [mul_le_of_le_one_right (abs_nonneg (speed a-speed b)) (brake_range c).2,
    mul_le_of_le_one_left (abs_nonneg (brake c-brake d)) (speed_bounds b).2,
    speed_lip a b,brake_lip c d]

lemma field_bound {q : ℝ → ℝ} {t : ℝ} (h : q t ∈ Icc 0 1) (z : ℝ × ℝ) :
    ‖field q t z‖ ≤ 2 := by
  have hh := rate_range z.1 z.2
  rw [field,Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs,max_le_iff]
  constructor
  · rcases le_total |z.2| 2 with hi|hi
    · rw [abs_mul,abs_neg,abs_of_nonneg hh.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans hi
    have hz : brake z.2 = 0 := max_eq_right (by linarith [le_max_left (|z.2|-1) 0])
    simp [rate,hz]
  rcases le_total |z.1| 1 with hi|hi
  · rw [abs_mul,abs_of_nonneg hh.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ?_
    linarith [abs_add_le z.1 (q t),abs_of_nonneg h.1,h.2]
  have hz : speed z.1 = 0 := by simp [speed,max_eq_right (sub_nonpos.mpr hi)]
  simp [rate,hz]

lemma factor_bound {a b c d D R : ℝ} (ha : a ∈ Icc 0 1)
    (hab : |a-b| ≤ 3*D) (hd : |d| ≤ R+1) (hcd : |c-d| ≤ D) :
    |a*c - b*d| ≤ (1+3*(R+1))*D := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1]
  have hh := (abs_nonneg _).trans hcd
  linarith [mul_le_of_le_one_left (abs_nonneg (c-d)) ha.2,
    mul_le_mul hab hd (abs_nonneg _) (by positivity)]

lemma field_lip {q : ℝ → ℝ} {t R : ℝ} (hR : 0 ≤ R) (h : q t ∈ Icc 0 1) :
    LipschitzOnWith ⟨1+3*(R+1),by positivity⟩ (field q t) (closedBall (0 : ℝ × ℝ) R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z _ u hu
  let D := dist z u
  have hz : |z.1-u.1| ≤ D ∧ |z.2-u.2| ≤ D := by
    simp [D,Prod.dist_eq,Real.dist_eq]
  have hh := mem_closedBall_zero_iff.mp hu
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hh
  have h₁ := factor_bound (rate_range z.1 z.2) (rate_lip hz.1 hz.2)
    (by linarith [hh.2] : |u.2| ≤ R+1) hz.2
  have h₂ := factor_bound (rate_range z.1 z.2) (rate_lip hz.1 hz.2)
    (by linarith [hh.1,abs_add_le u.1 (q t),abs_of_nonneg h.1,h.2] : |u.1+q t| ≤ R+1)
    (show |z.1 + q t - (u.1 + q t)| ≤ D by simpa using hz.1)
  change dist (field q t z) (field q t u) ≤ (1+3*(R+1))*D
  rw [field,field,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  simp only [neg_mul,neg_sub_neg,abs_sub_comm (rate u.1 u.2*u.2)]
  exact ⟨h₁,h₂⟩

end LongWind
