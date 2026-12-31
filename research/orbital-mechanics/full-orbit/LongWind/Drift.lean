import LongWind.Clock
import LongWind.Programs

/-!
# Comparing with a fixed circular clock

Project the two eccentricity coordinates onto a direction rotating at
constant speed one. The error in the derivative is the product of the
instantaneous speed defect and a transverse component, hence quadratic
in the amount of mass lost.
-/

noncomputable section
namespace LongWind
open OrbitLoss Set Real

def score (β : ℝ) (q r p : ℝ → ℝ) (t : ℝ) :=
  ((r t)⁻¹ - 1 + q t)*cos (t-β) + p t*sin (t-β)

def side (β : ℝ) (q r p : ℝ → ℝ) (t : ℝ) :=
  p t*cos (t-β) - ((r t)⁻¹ - 1 + q t)*sin (t-β)

variable {β T m t a b c v w : ℝ} {q θ r p : ℝ → ℝ}

lemma score_cont (d : Law T q) (n : Newton T θ q r p) :
    ContinuousOn (score β q r p) (Icc 0 T) :=
  ((n.motion.cy.add d.cont).mul (continuous_cos.comp_continuousOn (continuousOn_id.sub continuousOn_const))).add
    (n.cp.mul (continuous_sin.comp_continuousOn (continuousOn_id.sub continuousOn_const)))

lemma score_deriv (n : Newton T θ q r p) (ht : t ∈ Ioo 0 T) (h : HasDerivAt q m t) :
    HasDerivAt (score β q r p) (m*cos (t-β) + (1-((r t)⁻¹)^2)*side β q r p t) t := by
  convert (((n.motion.dy t ht).add h).mul ((hasDerivAt_id' t).sub_const β).cos).add
    ((n.motion.dp t ht).mul ((hasDerivAt_id' t).sub_const β).sin) using 1
  · rfl
  unfold side
  simp only [Pi.add_apply]
  ring

lemma side_bound (d : Law T q) (n : Newton T θ q r p) (ht : t ∈ Icc 0 T) :
    |side β q r p t| ≤ q t := by
  have hh := projection (n.motion.restrict ht.2) (n.turn.restrict ht.2) (d.restrict ht) ht.1
  have h₁ := hh (t-β+π/2)
  have h₂ := hh (t-β-π/2)
  simp only [sin_add (t-β),cos_add (t-β),sin_sub (t-β),cos_sub (t-β),sin_pi_div_two,cos_pi_div_two] at h₁ h₂
  rw [side,abs_le]
  constructor <;> linarith

lemma defect (d : Law T q) (n : Newton T θ q r p) (ht : t ∈ Icc 0 T) :
    |(1-((r t)⁻¹)^2)*side β q r p t| ≤ 4*(q T)^2 := by
  obtain ⟨hl,hu,_⟩ := strip (n.motion.restrict ht.2) (n.turn.restrict ht.2) (d.restrict ht) ht.1
  have hp := inv_pos.mpr (n.positive _ ht)
  have hh : 0 ≤ 1-((r t)⁻¹)^2 := by nlinarith
  have hq := d.mono ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  have hx : 1-((r t)⁻¹)^2 ≤ 4*q T := by nlinarith [sq_nonneg ((r t)⁻¹-1)]
  rw [abs_mul,abs_of_nonneg hh]
  exact (mul_le_mul hx ((side_bound (β := β) d n ht).trans hq) (abs_nonneg _) (hh.trans hx)).trans (by
    linarith)

def Bill (β Q : ℝ) (q r p : ℝ → ℝ) (a b v : ℝ) :=
  |score β q r p b - score β q r p a - v| ≤ 4*Q^2*(b-a)

lemma Bill.join {Q : ℝ} (h : Bill β Q q r p a b v) (k : Bill β Q q r p b c w) :
    Bill β Q q r p a c (v+w) := by
  unfold Bill at *
  rw [show score β q r p c - score β q r p a - (v+w) =
    (score β q r p b - score β q r p a - v) + (score β q r p c - score β q r p b - w) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h k).trans (by linarith))

lemma UniformLeg.bill (β : ℝ) (u : UniformLeg q a b m) (d : Law T q)
    (n : Newton T θ q r p) (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b) :
    Bill β (q T) q r p a b (m*(sin (b-β)-sin (a-β))) := by
  rcases hab.eq_or_lt with he|he
  · simp [Bill,he]
  let g := fun t => score β q r p t - m*sin (t-β)
  have cg : ContinuousOn g (Icc a b) := ((score_cont (β := β) d n).mono
    (Icc_subset_Icc ha hb)).sub ((continuous_sin.comp_continuousOn (continuousOn_id.sub continuousOn_const)).const_mul m)
  have dg (t : ℝ) (h : t ∈ Ioo a b) :
      HasDerivAt g ((1-((r t)⁻¹)^2)*side β q r p t) t := by
    convert (score_deriv (β := β) n (Ioo_subset_Ioo ha hb h) (u t h)).sub
      (((hasDerivAt_id' t).sub_const β).sin.const_mul m) using 1
    ring
  obtain ⟨s,hs,hh⟩ := exists_deriv_eq_slope g he cg
    (fun t h => (dg t h).differentiableAt.differentiableWithinAt)
  rw [(dg s hs).deriv,eq_div_iff (sub_pos.mpr he).ne'] at hh
  have hm := defect (β := β) d n (Ioo_subset_Icc_self (Ioo_subset_Ioo ha hb hs))
  unfold Bill
  rw [show score β q r p b-score β q r p a-m*(sin (b-β)-sin (a-β)) = g b-g a by unfold g; ring,
    ← hh,abs_mul,abs_of_pos (sub_pos.mpr he)]
  exact mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr he.le)

end LongWind
