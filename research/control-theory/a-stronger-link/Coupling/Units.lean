import Fast.Limit

/-! # Change of time units

Compress a pulse by a factor c>0 and multiply both drives by c.
The two costs, damping and middle coupling all scale by c. -/
namespace Chain
open Set
noncomputable section

variable {g K c P S : ℝ}

namespace Coupling

private def stretch (c : ℝ) (z : Amplitudes) : Amplitudes :=
  ⟨fun t => z.x (c*t),fun t => z.a (c*t),fun t => z.b (c*t),fun t => z.y (c*t)⟩

private def boosted (c : ℝ) (p : ℝ → ℝ) (t : ℝ) := c*p (c*t)

private theorem bill (hc : 0 < c) (l r : ℝ) (p : ℝ → ℝ) :
    fluence (boosted c p) (l/c) (r/c) = c*fluence p l r := by
  have H := intervalIntegral.integral_comp_mul_left (fun t => (p t)^2) (a := l/c)
    (b := r/c) hc.ne'
  rw [mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',smul_eq_mul] at H
  unfold fluence boosted
  simp only [mul_pow,intervalIntegral.integral_const_mul,H]
  field_simp

private theorem rescale (hc : 0 < c) (g K P S : ℝ) :
    joint g K P S ⊆ joint (c*g) (c*K) (c*P) (c*S) := by
  rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,bp,bs,rfl⟩
  have maps : MapsTo (fun t : ℝ => c*t) (Icc (l/c) (r/c)) (Icc l r) := by
    intro t ht
    exact ⟨(div_le_iff₀' hc).mp ht.1,(le_div_iff₀' hc).mp ht.2⟩
  refine ⟨l/c,r/c,boosted c p,boosted c s,stretch c z,div_le_div_of_nonneg_right hlr hc.le,
    by unfold boosted; fun_prop,by unfold boosted; fun_prop,?_,?_,?_,?_,?_⟩
  · simpa [Prepared,stretch,mul_div_cancel₀ _ hc.ne'] using iz
  · constructor <;> intro t ht
    · refine ((hz.input _ (maps ht)).comp t
        ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt maps).congr_deriv ?_
      simp [stretch,boosted]
      ring
    · refine ((hz.first _ (maps ht)).comp t
        ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt maps).congr_deriv ?_
      simp [stretch,boosted]
      ring
    · refine ((hz.second _ (maps ht)).comp t
        ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt maps).congr_deriv ?_
      simp [stretch,boosted]
      ring
    · refine ((hz.output _ (maps ht)).comp t
        ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt maps).congr_deriv ?_
      simp [stretch,boosted]
      ring
  · exact (bill hc l r p).trans_le (mul_le_mul_of_nonneg_left bp hc.le)
  · exact (bill hc l r s).trans_le (mul_le_mul_of_nonneg_left bs hc.le)
  · simp [stretch,mul_div_cancel₀ _ hc.ne']

end Coupling

theorem joint_scale (hc : 0 < c) (g K P S : ℝ) :
    joint (c*g) (c*K) (c*P) (c*S) = joint g K P S := by
  refine Subset.antisymm ?_ (Coupling.rescale hc g K P S)
  simpa only [inv_mul_cancel_left₀ hc.ne'] using Coupling.rescale (inv_pos.mpr hc)
    (c*g) (c*K) (c*P) (c*S)

theorem normalized (hc : 0 < c) (g K P S : ℝ) :
    joint (g/c) K (P/c) (S/c) = joint g (c*K) P S := by
  have H := joint_scale hc (g/c) K (P/c) (S/c)
  rw [mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne'] at H
  exact H.symm

end
end Chain
