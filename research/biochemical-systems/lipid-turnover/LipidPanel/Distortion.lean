import Mathlib.Tactic.Ring
import LipidPanel.Model
import LipidPanel.Odds

/-! # Propagation of relative bounds through a replacement step

Both retained and incoming weights may change. The incoming profile is
the same in the two updates, so the bounds need to cover the identity.
No division by a weight is required, even at complete replacement.
-/

namespace LipidPanel
noncomputable section

variable {ι : Type*}

/-- Each entry of y lies between u and D times u copies of its entry in x.
The multiplier interval contains one. -/
def Control (D u : ℝ) (x y : ι → ℝ) : Prop :=
  0 < u ∧ u ≤ 1 ∧ 1 ≤ D * u ∧ ∀ i, u * x i ≤ y i ∧ y i ≤ (D * u) * x i

/-- Retain a fraction s of the old profile and fill the rest from z. -/
def update (s : ℝ) (x z : ι → ℝ) (i : ι) : ℝ :=
  s * x i + (1 - s) * z i

/-- Multiply the bounds on old material and on its weight. The same
bounds cover the incoming material because it is unchanged. -/
theorem Control.next {D u K v s t : ℝ} {x y z : ι → ℝ}
    (h : Control D u x y) (c : Change K s t v) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) :
    Control (D * K) (u * v) (update s x z) (update t y z) := by
  obtain ⟨hu, ulo, uhi, bounds⟩ := h
  obtain ⟨hv, vlo, vhi, slow, shigh, zlow, zhigh⟩ := c
  have ht := (mul_nonneg hv.le hs).trans slow
  have ht' := (mul_nonneg hv.le (sub_nonneg.mpr hs')).trans zlow
  refine ⟨mul_pos hu hv, (mul_le_of_le_one_left hv.le ulo).trans vlo, ?_, fun i => ?_⟩
  · rw [mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le uhi vhi
  · have ux := mul_nonneg hu.le (hx i)
    have uz := mul_nonneg hu.le (hz i)
    obtain ⟨low, high⟩ := bounds i
    constructor
    · calc
        u * v * update s x z i =
            v * s * (u * x i) + v * (1 - s) * (u * z i) := by unfold update; ring
        _ ≤ update t y z i := add_le_add (mul_le_mul slow low ux ht)
          (mul_le_mul zlow (mul_le_of_le_one_left (hz i) ulo) uz ht')
    · calc
        update t y z i ≤
            K * v * s * (D * u * x i) + K * v * (1 - s) * (D * u * z i) :=
          add_le_add (mul_le_mul shigh high (ux.trans low) (ht.trans shigh))
            (mul_le_mul zhigh (le_mul_of_one_le_left (hz i) uhi) (hz i) (ht'.trans zhigh))
        _ = D * K * (u * v) * update s x z i := by unfold update; ring

private theorem scale_reading {D u k a m p x y : ℝ} (hu : 0 < u) (hi : 1 ≤ D * u)
    (bounds : u * x ≤ y ∧ y ≤ D * u * x) (ha : 0 < a)
    (read : p * m ≤ a * x ∧ a * x ≤ k * (p * m)) :
    u * p * m ≤ a * y ∧ a * y ≤ k * D * (u * p * m) := by
  constructor
  · calc
      u * p * m = u * (p * m) := mul_assoc _ _ _
      _ ≤ u * (a * x) := mul_le_mul_of_nonneg_left read.1 hu.le
      _ = a * (u * x) := mul_left_comm _ _ _
      _ ≤ a * y := mul_le_mul_of_nonneg_left bounds.1 ha.le
  · calc
      a * y ≤ a * (D * u * x) := mul_le_mul_of_nonneg_left bounds.2 ha.le
      _ = D * u * (a * x) := mul_left_comm _ _ _
      _ ≤ D * u * (k * (p * m)) :=
        mul_le_mul_of_nonneg_left read.2 (zero_le_one.trans hi)
      _ = k * D * (u * p * m) := by ring

/-- Each class absorbs its own lower multiplier into its sample scale.
The remaining distortion D enlarges the common observation factor. -/
theorem Control.seen {D u v k : ℝ} {a b : ι → ℝ} {m x y : Row ι}
    (h : Control D u x.pe y.pe) (g : Control D v x.pg y.pg)
    (hs : Seen k a b m x) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Seen (k * D) a b m y := by
  obtain ⟨hu, _, hi, pe⟩ := h
  obtain ⟨hv, _, hj, pg⟩ := g
  obtain ⟨p, q, hp, hq, read⟩ := hs
  exact ⟨u * p, v * q, mul_pos hu hp, mul_pos hv hq, fun i =>
    ⟨scale_reading hu hi (pe i) (ha i) (read i).1,
     scale_reading hv hj (pg i) (hb i) (read i).2⟩⟩

end
end LipidPanel
