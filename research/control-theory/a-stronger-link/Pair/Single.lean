import Pair.Observations

/-! # The unspent part of the one-drive limit

Keep both residuals in the one-drive proof. A later dynamic test will
show that they cannot both become arbitrarily small at bounded pump
fluence, even if the duration is unlimited. -/

namespace Chain
noncomputable section

/-- Leading pump cost per unit of log accuracy under a readout cap S. -/
def critical_slope (g K S : ℝ) : ℝ := (4*(g^2+K^2)-S^2)/(4*(S+2*g))

theorem critical_slope_pos {g K S : ℝ} (hg : 0 < g) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) : 0 < critical_slope g K S :=
  div_pos (sub_pos.mpr cap) (by positivity)

namespace Assist

/-- All constants depend only on loss, coupling and the readout budget.
Here m is the desired intermediate-amplitude ratio and α will calibrate
a test on the source side. -/
structure Tuning (g K S : ℝ) where
  m : ℝ
  j : ℝ
  u : ℝ
  d : ℝ
  α : ℝ
  β : ℝ
  beta : 0 < β
  mpos : 0 < m
  jpos : 0 < j
  high : 1 ≤ u
  cost : 0 < d
  pos : 0 < α
  small : α ≤ 1
  match_eq : m*K = g+S/2
  aux : j*m = K
  link : K*(u-1) = 2*g*m
  gap : 2*g*u = 2*g*m^2+d
  norm : limit g K S*(u+d/S) = 1
  tune : (1-α)*(g+j)-S/2 = 2*β+α

variable {g K S : ℝ}

theorem tuning (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) {β : ℝ} (hb : 0 < β)
    (upper : β < critical_slope g K S) : ∃ b : Tuning g K S, b.β = β := by
  let m := (S+2*g)/(2*K)
  let j := 2*K^2/(S+2*g)
  let u := 1+g*(S+2*g)/K^2
  let d := g*(4*(g^2+K^2)-S^2)/(2*K^2)
  have hj : 0 < j := by unfold j; positivity
  have H : g+j-S/2 = 2*critical_slope g K S := by
    unfold j critical_slope
    field_simp
    ring
  have delta : 0 < g+j-S/2-2*β := by linarith only [H,upper]
  let α := (g+j-S/2-2*β)/(g+j+1)
  have he : α*(g+j+1) = g+j-S/2-2*β := div_mul_cancel₀ _ (by positivity)
  refine ⟨⟨m,j,u,d,α,β,hb,by unfold m; positivity,hj,
    le_add_of_nonneg_right (by positivity),
    div_pos (mul_pos hg (sub_pos.mpr cap)) (by positivity),
    div_pos delta (by positivity),?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · exact (div_le_one (by positivity)).mpr (by linarith)
  · unfold m
    field_simp
    ring
  · unfold j m
    field_simp
  · unfold u m
    field_simp
    ring
  · unfold u d m
    field_simp
    ring
  · unfold limit u d
    field_simp
    ring
  · linear_combination -he

namespace Tuning

variable {l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes} (b : Tuning g K S)

/-- The discrepancy between the intermediate amplitudes. -/
def first (z : Amplitudes) (t : ℝ) : ℝ := z.a t-b.m*z.b t

/-- The discrepancy between the readout and its matched waveform. -/
def last (s : ℝ → ℝ) (z : Amplitudes) (Y t : ℝ) : ℝ := b.m*(Y*s t-S*z.b t)

/-- The endpoint term that would be lost by discarding leftover population. -/
def remainder (z : Amplitudes) (r : ℝ) : ℝ :=
  (z.x r)^2+(z.a r)^2+b.u*(z.b r)^2

private theorem readout (hlr : l ≤ r) (hs : Continuous s) (hz : Motion g K p s l r z)
    (iz : Prepared z l) (budget : fluence s l r ≤ S) :
    fluence (b.last s z (z.y r)) l r ≤ (b.m*S)^2*fluence z.b l r-b.m^2*S*(z.y r)^2 := by
  have he := integrated_residual hlr hs.continuousOn hz.b_cont (b.m*z.y r) (b.m*S)
  rw [hz.signal hlr hs,iz.2.2.2,sub_zero] at he
  have h : b.last s z (z.y r) = fun t => b.m*z.y r*s t-b.m*S*z.b t := by
    funext t
    unfold last
    ring
  rw [h,he]
  linear_combination (b.m*z.y r)^2 * budget

theorem ledger (hlr : l ≤ r) (hS : 0 < S)
    (hs : Continuous s) (hz : Motion g K p s l r z) (iz : Prepared z l)
    (budget : fluence s l r ≤ S) :
    b.remainder z r + 2*g*fluence (b.first z) l r +
    (b.d/(b.m*S)^2)*fluence (b.last s z (z.y r)) l r +
    (b.u+b.d/S)*(z.y r)^2 ≤ 1 := by
  have Hl := hz.loss hlr
  have Hf := hz.flow hlr
  have hi := integrated_residual hlr hz.a_cont hz.b_cont 1 b.m
  simp only [one_mul,one_pow] at hi
  have ho := b.readout hlr hs hz iz budget
  obtain ⟨ix,ia,ib,iy⟩ := iz
  simp only [population,right,ix,ia,ib,iy] at Hl Hf
  have hm := b.mpos
  have hd := b.cost
  have aux : b.d/(b.m*S)^2*fluence (b.last s z (z.y r)) l r +
      b.d/S*(z.y r)^2 ≤ b.d*fluence z.b l r := by
    apply le_of_mul_le_mul_left _ (show 0 < (b.m*S)^2 by positivity)
    field_simp
    linear_combination ho
  unfold remainder first
  linear_combination Hl + (b.u-1) * Hf + 2*g * hi + aux +
    2*cross z.a z.b l r * b.link - fluence z.b l r * b.gap

end Tuning
end Assist
end
end Chain
