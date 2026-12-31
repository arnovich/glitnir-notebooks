import OrbitLoss.Existence

/-! Hypotheses on the scalar radial comparison equation over a half orbit. -/
noncomputable section
namespace HalfOrbit
open Set Real

structure Bounds (T : ℝ) (A C v : ℝ → ℝ) : Prop where
  time : T ∈ Icc 0 π
  ca : ContinuousOn A (Icc 0 T)
  cc : ContinuousOn C (Icc 0 T)
  cv : ContinuousOn v (Icc 0 T)
  lo : ∀ t ∈ Icc 0 T, -(1:ℝ)/16 ≤ A t
  hi : ∀ t ∈ Icc 0 T, A t ≤ 3 * C t / 2
  cpos : ∀ t ∈ Icc 0 T, 0 < C t
  cle : ∀ t ∈ Icc 0 T, C t ≤ 2
  amax : ∀ t ∈ Icc 0 T, A t ≤ 1 + v t
  v0 : ∀ t ∈ Icc 0 T, 0 ≤ v t
  v2 : ∀ t ∈ Icc 0 T, v t ≤ 2
  vint : (∫ t in (0:ℝ)..T, v t) ≤ 2 / √3

structure Adjoint (T : ℝ) (A C : ℝ → ℝ) (b : ℝ) (w p : ℝ → ℝ) : Prop where
  cw : ContinuousOn w (Icc 0 T)
  cp : ContinuousOn p (Icc 0 T)
  dw : ∀ t ∈ Ioo 0 T, HasDerivAt w (p t) t
  dp : ∀ t ∈ Ioo 0 T, HasDerivAt p (b*C t - A t*w t) t

end HalfOrbit
