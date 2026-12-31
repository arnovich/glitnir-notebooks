import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import LongWind.Obstruction

/-! Beyond two periods, the competitor's first harmonic never exceeds
four. It remains smaller still when the deadline is near 4π. The
target can eventually extend its third interval to beat four. -/

noncomputable section
namespace LongWind.Far
open OrbitLoss Set Real

def threshold := 4*π+π/6
def advance (T : ℝ) : ℝ := if T < threshold then 0 else π/6
def stop (T : ℝ) := 4*π + advance T
def edge (T : ℝ) := π/2 - advance T

def reward (T : ℝ) :=
  sin (stop T) - harmonic (edge T) (3*π/2) (5*π/2) (7*π/2)

variable {T F a b c d : ℝ}

lemma early (ht : T < threshold) : reward T = 4 := by
  have he : stop T = duration := by simp [stop,advance,ht,duration]
  have hw : edge T = π/2 := by simp [edge,advance,ht]
  rw [reward,hw,he,sin_duration,target_harmonic]
  norm_num

lemma late (ht : threshold ≤ T) : 4+1/3 ≤ reward T := by
  have he : sin (stop T) = 1/2 := by
    rw [stop,advance,ite_eq_right ht.not_gt,show 4*π+π/6 = π/6+2*π+2*π by ring,
      sin_add_two_pi,sin_add_two_pi,sin_pi_div_six]
  have hw : sin (edge T) = √3/2 := by
    rw [edge,advance,ite_eq_right ht.not_gt,sin_pi_div_two_sub,cos_pi_div_six]
  have hu := target_harmonic
  rw [harmonic,sin_pi_div_two] at hu
  rw [reward,he,harmonic,hw]
  have hs : 5/3 ≤ √3 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg (3:ℝ)]
  linarith

lemma advantage (t : Times T a b c d) :
    harmonic a b c d + 1/3 ≤ reward T := by
  rcases lt_or_ge T threshold with ht | ht
  · rw [early ht]
    rcases le_or_gt d duration with hd|hd
    · have h : Times duration a b c d := ⟨t.start,t.first,t.gap,t.second,hd⟩
      linarith [h.bound]
    have hu := le_of_abs_le (abs_sin_sub_sin_le d duration)
    rw [abs_of_pos (sub_pos.mpr hd),sin_duration] at hu
    unfold duration at hu
    unfold threshold at ht
    unfold harmonic
    linarith [t.end_le,pi_lt_d2,sin_le_one b,neg_one_le_sin a,neg_one_le_sin c]
  apply le_trans _ (late ht)
  unfold harmonic
  linarith [sin_le_one b,sin_le_one d,neg_one_le_sin a,neg_one_le_sin c]

end LongWind.Far
