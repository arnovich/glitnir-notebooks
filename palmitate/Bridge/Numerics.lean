module

public import Bridge.Slope

/-!
Scalar inequalities for the LPA comparison. They are proved over ℝ,
with the printed constants interpreted as exact decimal rationals.
A half-open interval [a,b) is parametrized by (a+b*y)/(1+y), y ≥ 0.
The other endpoint is checked separately.
-/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover

theorem over_interval {a b : ℝ} (P : ℝ → Prop)
    (last : P b) (inside : ∀ y : ℝ, 0 ≤ y → P ((a + b*y)/(1+y)))
    {w : ℝ} (lo : a ≤ w) (hi : w ≤ b) : P w := by
  rcases hi.eq_or_lt with rfl | h
  · exact last
  let y := (w - a) / (b - w)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr lo) (by linarith only [h])
  have he : (a + b*y)/(1+y) = w := by
    rw [div_eq_iff (by positivity)]
    unfold y
    have hn : 0 < b - w := by linarith only [h]
    field_simp
    ring
  exact he ▸ inside y hy

def maxFeedback (w : ℝ) := 11966.4 / (1200 + w)
def slopeAt (w : ℝ) := 0.53 * (890-w) / (2560+w)
def factor (w : ℝ) := (0.36*w + 7.35) / (2560+w)
def factorRate (w : ℝ) := 914.25 / (2560+w)^2

theorem feedback_le {x : X} {w : ℝ} (lo : 0 ≤ w) (hi : w ≤ stock x) :
    feedback x ≤ maxFeedback w := by
  have hp : 0 < ki + w := add_pos_of_pos_of_nonneg (by norm_num [ki]) lo
  apply le_trans (div_le_div_of_nonneg_left (by norm_num [kB, ki]) hp
    (add_le_add_right hi ki))
  unfold maxFeedback
  rw [div_le_div_iff₀ hp (by positivity)]
  unfold kB ki
  linarith only [lo]

theorem factor_split (w : ℝ) (hw : 0 ≤ w) :
    slopeAt w + 2 * factor w = 0.19 := by
  unfold slopeAt factor
  field_simp
  ring

set_option maxHeartbeats 1500000 in
theorem slopeAt_ok (w : ℝ) (hw : 0 ≤ w) (hu : w ≤ 2800) :
    Slope (maxFeedback w) (slopeAt w) := by
  refine over_interval (fun x => Slope (maxFeedback x) (slopeAt x)) ?_ ?_ hw hu
  · constructor <;> norm_num [maxFeedback, slopeAt]
  intro y hy
  unfold maxFeedback slopeAt
  constructor
  case range => constructor <;> field_simp <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  all_goals field_simp; apply sub_nonneg.mp; ring_nf; positivity

end Bridge
