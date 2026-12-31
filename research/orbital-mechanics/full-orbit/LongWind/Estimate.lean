import LongWind.Drift

/-! Add the estimates from the five legs. For a terminal time of 4π the
circular projection returns to its initial orientation. Its value then
measures the reciprocal radius up to the common shift by total loss. -/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

def harmonic (a b c d : ℝ) := sin b - sin a + (sin d - sin c)

variable {T m n a b c d : ℝ} {q θ r p : ℝ → ℝ}

theorem Times.cost (β : ℝ) (h : Times T a b c d) (w : Law T (program m n a b c d))
    (z : Newton T θ (program m n a b c d) r p) :
    Bill β (program m n a b c d T) (program m n a b c d) r p 0 T
      (m*(sin (T-β)-sin (0-β)) + (n-m)*harmonic (a-β) (b-β) (c-β) (d-β)) := by
  obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := h.legs m n
  have hb := h.start.trans h.first
  have hc := hb.trans h.gap
  have hd := hc.trans h.second
  have hc' := h.second.trans h.end_le
  have hb' := h.gap.trans hc'
  have ha' := h.first.trans hb'
  have k := ((((l₁.bill β w z le_rfl ha' h.start).join
    (l₂.bill β w z h.start hb' h.first)).join
    (l₃.bill β w z hb hc' h.gap)).join
    (l₄.bill β w z hc h.end_le h.second)).join
    (l₅.bill β w z hd le_rfl h.end_le)
  convert k using 1
  unfold harmonic
  ring

def duration := 4*π
def cap : ℝ := 1/10000
def loss := 2*π*cap

lemma duration_pos : 0 < duration := by unfold duration; positivity
lemma cap_pos : 0 < cap := by norm_num [cap]
lemma loss_small : loss < 1/2 := by unfold loss cap; linarith [pi_lt_d2]

lemma small_error : 4*loss^2*duration < 1/50000 := by
  have hh : π^3 ≤ (3.1416:ℝ)^3 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le _
  unfold loss cap duration
  linarith

lemma sin_duration : sin duration = 0 := by
  rw [show duration = 2*π+2*π by unfold duration; ring,sin_add_two_pi,sin_two_pi]

lemma cos_duration : cos duration = 1 := by
  rw [show duration = 2*π+2*π by unfold duration; ring,cos_add_two_pi,cos_two_pi]

theorem estimate (h : Times duration a b c d)
    (w : Law duration (program m n a b c d)) (he : program m n a b c d duration = loss)
    (z : Newton duration θ (program m n a b c d) r p) :
    |(r duration)⁻¹ - 1 + loss - (n-m)*harmonic a b c d| < 1/50000 := by
  have hb := h.cost 0 w z
  unfold Bill at hb
  simp [score,sin_duration,cos_duration,z.r0,z.p0,w.start,he] at hb
  exact lt_of_le_of_lt hb small_error

end LongWind
