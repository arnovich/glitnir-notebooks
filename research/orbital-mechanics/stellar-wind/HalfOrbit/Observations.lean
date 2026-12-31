import Wind.Switches
import LongWind.Unique

/-! The three measured coordinates in the order used by the comparison proof. -/
noncomputable section
namespace HalfOrbit
open Set Real Wind OrbitLoss

structure Frame (T F Q : ℝ) : Prop where
  duration : T ∈ Icc 0 π
  rate : 0 < F
  loss : Q ∈ Ico 0 1
  capacity : Q ≤ F*T

def Reading (T F Q : ℝ) (q : ℝ → ℝ) (a b c : ℝ) : Prop :=
  Capped T F id q ∧ q T = Q ∧
  ∃ θ r p, Newton T θ q r p ∧ -θ T = a ∧ r T = b ∧ -p T = c

structure Orders (T F Q : ℝ) : Prop where
  ordered : ∀ {q f : ℝ → ℝ} {a b c x y z : ℝ}, Reading T F Q q a b c →
    Reading T F Q f x y z → (∀ t ∈ Icc 0 T, q t ≤ f t) →
    a ≤ x ∧ (a = x → EqOn q f (Icc 0 T))
  crossed : ∀ {q f : ℝ → ℝ} {a b c x y z : ℝ}, Reading T F Q q a b c →
    Reading T F Q f x y z → a = x → ∀ {s : ℝ}, s ∈ Icc 0 T →
    (∀ t ∈ Icc 0 s, q t ≤ f t) → (∀ t ∈ Icc s T, f t ≤ q t) →
    y ≤ b ∧ (y = b → EqOn q f (Icc 0 T))
  twice : ∀ {q f : ℝ → ℝ} {a b c x y z : ℝ}, Reading T F Q q a b c →
    Reading T F Q f x y z → a = x → b = y → Alternates T q f →
    z ≤ c ∧ (z = c → EqOn q f (Icc 0 T))

end HalfOrbit
