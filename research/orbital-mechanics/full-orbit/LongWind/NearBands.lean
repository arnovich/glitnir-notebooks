import LongWind.Intervals
import LongWind.NearRatio

/-! A pair of symmetric idle intervals produces three active intervals.
Their circular-clock advantage persists in the physical dynamics. -/

noncomputable section
namespace LongWind.Near
open OrbitLoss Set Real

structure Window (h F : ℝ) : Prop where
  positive : 0 < h
  half : h ≤ π/2
  rate : 0 < F
  small : F ≤ h^3/20000

/-- Full rate on [0,h], [3h,2π+h] and [2π+3h,2π+4h]. -/
def target (h F : ℝ) := program F 0 h (3*h) (2*π+h) (2*π+3*h)

variable {h F : ℝ} {q θ r p : ℝ → ℝ}

lemma Window.width (w : Window h F) : h ∈ Icc 0 (π/2) := ⟨w.positive.le,w.half⟩

lemma Window.duration (w : Window h F) : 0 ≤ deadline h := by
  unfold deadline
  linarith [pi_pos,w.positive]

lemma Window.feasible (w : Window h F) : budget F ≤ 1 := by
  have hh : h ≤ 2 := by linarith [w.half,pi_lt_d2]
  have h₁ : F ≤ 1/100 := by linarith [pow_le_pow_left₀ w.positive.le hh 3,w.small]
  unfold budget
  linarith [mul_le_mul pi_lt_d2.le h₁ w.rate.le (by norm_num)]

lemma Window.noise (w : Window h F) : 4*(budget F)^2*deadline h < F*value h/10 := by
  have hu : deadline h ≤ 4*π := by unfold deadline; linarith [w.half]
  have ht := mul_le_mul_of_nonneg_left hu (sq_nonneg π)
  have he : 16*π^2*deadline h < 2000 := by
    linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 3]
  have hs : F^2 ≤ F*value h/20000 := by
    have hh : F ≤ value h/20000 := by linarith [w.small,cubic w.width]
    linarith [mul_le_mul_of_nonneg_left hh w.rate.le]
  unfold budget
  linarith [mul_lt_mul_of_pos_right he (pow_pos w.rate 2)]

lemma Window.switches (w : Window h F) :
    Times (deadline h) h (3*h) (2*π+h) (2*π+3*h) := by
  unfold deadline
  constructor <;> linarith [pi_pos,w.positive,w.half]

lemma Window.spends (w : Window h F) : target h F (deadline h) = budget F := by
  rw [target,w.switches.finish]
  unfold budget deadline
  ring

lemma Window.cap (w : Window h F) : Capped (deadline h) F id (target h F) :=
  w.switches.cap (right_mem_Icc.mpr w.rate.le) (left_mem_Icc.mpr w.rate.le)

lemma exact_response (h F : ℝ) :
    F*(sin (deadline h-2*h) - sin (0-2*h)) +
      (0-F)*harmonic (h-2*h) (3*h-2*h) (2*π+h-2*h) (2*π+3*h-2*h) = -F*value h := by
  rw [harmonic,show h-2*h = -h by ring, show 3*h-2*h = h by ring,
    show 2*π+h-2*h = -h+2*π by ring,show 2*π+3*h-2*h = h+2*π by ring,
    show deadline h-2*h = 2*h+2*π by unfold deadline; ring]
  simp only [sin_add_two_pi,zero_sub,sin_neg,sin_two_mul,value]
  ring

lemma target_band (w : Window h F) (z : Newton (deadline h) θ (target h F) r p) :
    score (2*h) (target h F) r p (deadline h) < -(9*F*value h/10) := by
  have hh := of_cap w.rate.le w.cap (w.spends.trans_le w.feasible)
  have he := w.switches.cost (2*h) hh z
  rw [exact_response] at he
  change Bill (2*h) (target h F (deadline h)) (target h F) r p 0 (deadline h) (-F*value h) at he
  have hz : score (2*h) (target h F) r p 0 = 0 := by simp [score,z.r0,z.p0,hh.start]
  rw [Bill,hz,w.spends,sub_zero,sub_zero] at he
  linarith [(abs_lt.mp (he.trans_lt w.noise)).2]

lemma two_band (w : Window h F) (k : Pulses (deadline h) F q) (e : q (deadline h) = budget F)
    (z : Newton (deadline h) θ q r p) :
    -(8*F*value h/10) < score (2*h) q r p (deadline h) := by
  obtain ⟨a,b,c,d,t,l,m⟩ := k.cost w.duration w.rate e w.feasible z (2*h)
  have hl := harmonic_floor w.width t l
  have hv := ratio w.width
  have hs := mul_pos w.rate ((pow_pos w.positive 3).trans_le (cubic w.width))
  linarith [mul_le_mul_of_nonneg_left hl w.rate.le,mul_le_mul_of_nonneg_left hv w.rate.le,
    (abs_lt.mp (m.trans_lt w.noise)).1]

end LongWind.Near
