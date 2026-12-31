import Rigidity.Ends

/-! # Exact criterion on and above the matching line -/
namespace Chain
noncomputable section

variable {g K P S : ℝ}

/-- The upper envelope in the region (P+2g)(S+2g)≥4K²
leaves a strictly positive margin under unequal subcritical caps,
even allowing experiments of arbitrarily long duration. -/
theorem unequal_gap (hg : 0 < g) (hk : 0 < K) (hp : 0 < P) (hs : 0 < S)
    (cp : P^2 < 4*(g^2+K^2)) (cs : S^2 < 4*(g^2+K^2))
    (above : 4*K^2 ≤ (P+2*g)*(S+2*g)) (hne : P ≠ S) :
    ∃ U < envelope g K P S, ∀ z ∈ joint g K P S, z ≤ U := by
  obtain ⟨q⟩ := Rigidity.parameters hg hk hp hs (strict_region hg hk hs cp cs)
    (strict_region hg hk hp cs cp) cs above
  exact q.gap hg hp hs hne

/-- In this region the envelope is the true supremum precisely on the diagonal. -/
theorem high_iff (hg : 0 < g) (hk : 0 < K) (hp : 0 < P) (hs : 0 < S)
    (cp : P^2 < 4*(g^2+K^2)) (cs : S^2 < 4*(g^2+K^2))
    (above : 4*K^2 ≤ (P+2*g)*(S+2*g)) :
    IsLUB (joint g K P S) (envelope g K P S) ↔ P = S := by
  constructor
  · intro sharp
    by_contra hne
    obtain ⟨_,hu,h⟩ := unequal_gap hg hk hp hs cp cs above hne
    exact hu.not_ge (sharp.2 fun _ hz => h _ hz)
  · rintro rfl
    exact equal_sharp hg hk hp cp.le

end
end Chain
