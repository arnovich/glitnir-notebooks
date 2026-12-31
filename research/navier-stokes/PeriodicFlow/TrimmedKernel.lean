import PeriodicFlow.TriBound
import PeriodicFlow.TriExchange

/-! Subtract the same allowance from the magnitude on each side of zero.
The retained term is continuous and keeps the sign of the original work. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped InnerProductSpace

def triKernel (v : Spectrum) (k q : RefGrid) :=
  ‖v k‖ * (‖v (k-q)‖ * (frequency q * ‖v q‖))

theorem tri_kernel_nonneg (v : Spectrum) (k q : RefGrid) : 0 ≤ triKernel v k q :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
    (mul_nonneg (frequency_nonneg _) (norm_nonneg _)))

def triTrim (y p : ℝ) := max (y-p) 0 + min (y+p) 0

theorem tri_trim_le (y : ℝ) {p : ℝ} (hp : 0 ≤ p) : y ≤ triTrim y p + p := by
  unfold triTrim
  rcases le_total (y+p) 0 with h | h
  · rw [min_eq_left h]
    linarith only [hp, le_max_right (y-p) 0]
  · rw [min_eq_right h]
    linarith only [le_max_left (y-p) 0]

def triTerm (L δ : ℝ) (v : Spectrum) (k q : RefGrid) :=
  triTrim ((max (frequency k ^ 2) L - max (frequency q ^ 2) L) * triExchange v k q)
    (δ * frequency k ^ 2 * triKernel v k q)

theorem tri_term_cont {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut N T Z z g) (L δ : ℝ) (k q : RefGrid) :
    ContinuousOn (fun t => triTerm L δ (velocity frequency (z t)) k q) (Icc 0 T) := by
  let v := fun t => velocity frequency (z t)
  have c (r : RefGrid) : ContinuousOn (fun t => v t r) (Icc 0 T) := cut.path.vel.cont r
  have work : ContinuousOn (fun t => Complex.I * ⟪refVector k, v t (k-q)⟫_ℂ *
      ⟪v t k, v t q⟫_ℂ) (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.inner (c (k-q)))).mul ((c k).inner (c q))
  have cy : ContinuousOn (fun t => (max (frequency k ^ 2) L - max (frequency q ^ 2) L) *
      triExchange (v t) k q) (Icc 0 T) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn work).neg
  have cp : ContinuousOn (fun t => δ * frequency k ^ 2 * triKernel (v t) k q) (Icc 0 T) :=
    continuousOn_const.mul ((c k).norm.mul ((c (k-q)).norm.mul (continuousOn_const.mul (c q).norm)))
  exact ((cy.sub cp).sup continuousOn_const).add ((cy.add cp).inf continuousOn_const)

end PeriodicFlow
