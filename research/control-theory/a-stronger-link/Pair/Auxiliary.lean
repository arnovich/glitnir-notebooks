import Pair.Transport

/-! # No finite auxiliary budget reproduces the one-drive supremum

Fix a subcritical budget S at one end. The other end can be driven
arbitrarily strongly at isolated instants, but a finite fluence P still
costs at least A exp(−HP) of the terminal population, for constants
depending only on g, K and S. -/

namespace Chain
noncomputable section

variable {g K S P : ℝ}

private theorem exchange (g K P S : ℝ) : joint g K P S ⊆ joint g K S P := by
  rintro _ ⟨l,r,p,s,z,hlr,hp,hs,iz,hz,bp,bs,rfl⟩
  obtain ⟨w,iw,hw⟩ := exists_motion (neg_le_neg hlr) g K (mirror_cont hs) (mirror_cont hp)
  refine ⟨-r,-l,mirror s,mirror p,w,neg_le_neg hlr,mirror_cont hs,mirror_cont hp,
    iw,hw,(mirror_cost s l r).trans_le bs,(mirror_cost p l r).trans_le bp,?_⟩
  rw [reciprocal hlr hz hw iz iw]

/-- Joint caps can be exchanged without changing the attainable set. -/
theorem joint_swap (g K P S : ℝ) : joint g K P S = joint g K S P :=
  Set.Subset.antisymm (exchange _ _ _ _) (exchange _ _ _ _)

namespace Assist.Tuning
variable (b : Tuning g K S)

def coefficient : ℝ := b.α*limit g K S/(b.conversion*Real.exp (b.speed*S))

theorem coefficient_pos (hg : 0 < g) (hk : 0 < K) (hs : 0 < S) :
    0 < b.coefficient := by
  have hc := b.conversion_pos hg
  have ha := b.pos
  unfold coefficient limit
  positivity

theorem separation (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    {z : ℝ} (hz : z ∈ joint g K P S) :
    b.coefficient*Real.exp (-(b.speed*P)) ≤ limit g K S-z := by
  obtain ⟨l,r,p,s,w,hlr,hp,hc,iz,hw,bp,bs,rfl⟩ := hz
  have ht := b.transport hlr hg hs hp hc hw iz bp bs
  have hM : 0 < limit g K S := by unfold limit; positivity
  have ha := b.conversion_pos hg
  have hn : limit g K S*(1-(b.u+b.d/S)*(w.y r)^2) = limit g K S-(w.y r)^2 := by
    rw [mul_sub,mul_one,← mul_assoc,b.norm,one_mul]
  have h : b.α*limit g K S ≤ Real.exp (b.speed*(P+S))*b.conversion*
      (limit g K S-(w.y r)^2) := by
    rw [← hn]
    linear_combination limit g K S * ht
  rw [mul_add,Real.exp_add] at h
  rw [coefficient,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (div_le_iff₀ (by positivity)).mpr
  linear_combination h

end Assist.Tuning

/-- The lower bound has every logarithmic slope below the critical value. -/
theorem tuned_lower (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) {β : ℝ} (hb : 0 < β)
    (upper : β < critical_slope g K S) :
    ∃ A : ℝ, 0 < A ∧ ∀ P z, z ∈ joint g K P S →
      A*Real.exp (-(P/β)) ≤ limit g K S-z := by
  obtain ⟨b,hb'⟩ := Assist.tuning hg hk hs cap hb upper
  refine ⟨b.coefficient,b.coefficient_pos hg hk hs,?_⟩
  intro P z hz
  have H := b.separation hg hk hs hz
  rwa [Assist.Tuning.speed,hb',one_div,inv_mul_eq_div] at H

/-- The gap is uniform over all finite windows, and holds for every finite
auxiliary budget, including budgets larger than the saturation threshold. -/
theorem auxiliary_gap (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) :
    ∃ A H : ℝ, 0 < A ∧ 0 < H ∧ ∀ P z, z ∈ joint g K P S →
      A*Real.exp (-(H*P)) ≤ limit g K S-z := by
  have h := critical_slope_pos hg hs cap
  obtain ⟨b,_⟩ := Assist.tuning hg hk hs cap (half_pos h) (half_lt_self h)
  exact ⟨b.coefficient,b.speed,b.coefficient_pos hg hk hs,b.speed_pos,
    fun _ _ => b.separation hg hk hs⟩

theorem finite_gap (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) (P : ℝ) :
    ∃ b < limit g K S, ∀ z ∈ joint g K P S, z ≤ b := by
  obtain ⟨A,H,ha,_,gap⟩ := auxiliary_gap hg hk hs cap
  refine ⟨limit g K S-A*Real.exp (-(H*P)),sub_lt_self _ (by positivity),?_⟩
  intro z hz
  linarith only [gap P z hz]

/-- The auxiliary budget needed for tolerance ε grows at least logarithmically. -/
theorem auxiliary_log (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 < 4*(g^2+K^2)) :
    ∃ A H : ℝ, 0 < A ∧ 0 < H ∧ ∀ P z ε, z ∈ joint g K P S →
      0 < ε → limit g K S-z ≤ ε → Real.log (A/ε) ≤ H*P := by
  obtain ⟨A,H,ha,hh,gap⟩ := auxiliary_gap hg hk hs cap
  refine ⟨A,H,ha,hh,?_⟩
  intro P z ε hz hε close
  have h := (gap P z hz).trans close
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h
  rw [Real.log_le_iff_le_exp (by positivity),div_le_iff₀' hε]
  exact h

end
end Chain
