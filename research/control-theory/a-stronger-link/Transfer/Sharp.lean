import Transfer.Truncation
import Transfer.Upper

/-! # The cap is sharp

The matching controls are used only on a finite interval. The error bound
counts the effect of replacing the exact profile at the left endpoint by the
required preparation. Passing to the supremum is therefore legitimate. -/
namespace Chain
noncomputable section

variable {g K F : ℝ}

/-- The Stokes drive alone costs at most F on every finite interval. -/
theorem fits (hF : 0 < F) (l r : ℝ) : fluence (Shape.stokesPulse F) l r ≤ F := by
  rw [Shape.stokes_cost]
  exact mul_le_of_le_one_right hF.le ((sub_le_self _ (ramp_pos F l).le).trans (ramp_lt_one F r).le)

/-- A finite pulse length suffices for any positive population error. -/
theorem long_enough (hF : 0 < F) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ 12 * ramp F (-T) ≤ ε := by
  have hn : 0 < 12/ε := by positivity
  have hb : 1 ≤ 1 + 12/ε := le_add_of_nonneg_right hn.le
  let T := Real.log (1+12/ε)/F
  refine ⟨T, div_nonneg (Real.log_nonneg hb) hF.le, ?_⟩
  have ht : F*T = Real.log (1+12/ε) := by unfold T; field_simp
  rw [ramp_neg, ramp, ht, Real.exp_log (by positivity)]
  have he : 1 - (1+12/ε)/(1+(1+12/ε)) = ε/(2*ε+12) := by
    field_simp
    ring
  rw [he, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [sq_nonneg ε]

/-- Every shape gives the finite-window estimate from a pure initial state. -/
theorem approximate (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (T : ℝ) (hT : 0 ≤ T) :
    ∃ u ∈ outputs g K F .stokes, limit g K F - 12*ramp F (-T) ≤ u := by
  obtain ⟨h⟩ := shape_exists hg hK hF hmax
  obtain ⟨v, iv, hv⟩ := exists_motion (neg_le_self hT) g K h.pump_cont (Shape.stokes_cont F)
  exact ⟨(v.y T)^2, ⟨-T,T,h.pumpPulse,Shape.stokesPulse F,v,neg_le_self hT,h.pump_cont,
    Shape.stokes_cont F,iv,hv,fits hF _ _,rfl⟩, h.finite_lower hg hK hF hT iv hv⟩

private theorem sharp_stokes (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) : IsLUB (outputs g K F .stokes) (limit g K F) := by
  constructor
  · rintro _ ⟨l,r,p,s,z,hlr,_,hs,iz,hz,hb,rfl⟩
    exact stokes_bound hlr hg hK hF hmax hs hz iz hb
  · intro b hb
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨T,hT,he⟩ := long_enough hF hε
    obtain ⟨u,hu,hl⟩ := approximate hg hK hF hmax T hT
    linarith only [hl,he,hb hu]

/-- Exact supremum for a cap on either specified drive. -/
theorem sharp (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (side : Side) :
    IsLUB (outputs g K F side) (limit g K F) := by
  cases side with
  | pump => rw [same_outputs]; exact sharp_stokes hg hK hF hmax
  | stokes => exact sharp_stokes hg hK hF hmax

end
end Chain
