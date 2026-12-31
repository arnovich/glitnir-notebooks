import PeriodicFlow.InitialSpectrum
import PeriodicFlow.Pressure

/-! Galerkin energy cancellation. Summing the transport terms over the
output and the transported mode makes their exchange antisymmetry explicit.
The pressure gradient contributes nothing to the velocity pairing. -/
noncomputable section
namespace PeriodicFlow
open scoped InnerProductSpace ComplexConjugate

private def exchange (a : Spectrum) (k q : RefGrid) : ℝ :=
  (Complex.I * ⟪refVector k, a (k-q)⟫_ℂ * ⟪a k, a q⟫_ℂ).re

private theorem exchange_swap {a : Spectrum} (data : PhysicalData a) (k q : RefGrid) :
    exchange a k q = -exchange a q k := by
  have shift : ⟪refVector k, a (k-q)⟫_ℂ = ⟪refVector q, a (k-q)⟫_ℂ := by
    conv_lhs => arg 2; rw [← sub_add_cancel k q,ref_add]
    rw [inner_add_left,data.div,zero_add]
  have mirror : conj ⟪refVector q, a (q-k)⟫_ℂ = ⟪refVector q, a (k-q)⟫_ℂ := by
    have hr (j : Fin 3) : conj (a (q-k) j) = a (k-q) j := by
      rw [← data.real (q-k) j,neg_sub]
    simp [PiLp.inner_apply,RCLike.inner_apply,hr,refVector]
  unfold exchange
  rw [← Complex.conj_re (Complex.I * ⟪refVector q, a (q-k)⟫_ℂ * ⟪a q,a k⟫_ℂ)]
  rw [map_mul,map_mul,Complex.conj_I,mirror,inner_conj_symm,shift,neg_mul,neg_mul,
    Complex.neg_re,neg_neg]

private theorem direction_scale (k : RefGrid) (v : RefSpace) :
    (frequency k : ℂ) * ⟪refDirection k,v⟫_ℂ = ⟪refVector k,v⟫_ℂ := by
  by_cases hk : k = 0
  · simp [hk,frequency_zero,refVector,PiLp.inner_apply,RCLike.inner_apply]
  have eq : (frequency k : ℂ) • refDirection k = refVector k := by
    rw [Complex.coe_smul,refDirection,frequency,smul_inv_smul₀ (mt (ref_length_zero k).mp hk)]
  rw [← eq,inner_smul_left,Complex.conj_ofReal]

private theorem exchange_row {a : Spectrum} (data : PhysicalData a)
    (S : Finset RefGrid) (off : ∀ k ∉ S, a k = 0) (k : RefGrid) :
    (⟪a k, transport a k⟫_ℂ).re = ∑ q ∈ S, exchange a k q := by
  have drop (q : RefGrid) (hq : q ∉ S) : orderedInteraction a k (Equiv.subLeft k q) = 0 := by
    simp [orderedInteraction,off q hq]
  rw [(pressure_transport (product_summable data.rapid) k).2,
    ← (Equiv.subLeft k).tsum_eq (orderedInteraction a k),tsum_eq_sum drop,
    Finset.smul_sum,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Equiv.subLeft_apply,orderedInteraction,sub_sub_cancel,smul_smul,inner_smul_right,
    mul_assoc Complex.I,direction_scale]
  rfl

/-- Signed input to mode k from q, with the transporting mode k-q. -/
def triExchange (a : Spectrum) (k q : RefGrid) : ℝ := -exchange a k q

theorem tri_swap {a : Spectrum} (data : PhysicalData a) (k q : RefGrid) :
    triExchange a k q = -triExchange a q k :=
  congrArg Neg.neg (exchange_swap data k q)

/-- Summing the incoming transfers recovers the projected work at one mode. -/
theorem tri_row {a : Spectrum} (data : PhysicalData a)
    (S : Finset RefGrid) (off : ∀ k ∉ S, a k = 0) (k : RefGrid) :
    inner ℝ (a k) (velocity frequency (flux refDirection a) k) =
      ∑ q ∈ S, triExchange a k q := by
  have orth : ⟪a k,refVector k⟫_ℂ = 0 := by
    rw [← inner_conj_symm,data.div,map_zero]
  have eq := congrArg (fun z : RefSpace => ⟪a k,z⟫_ℂ) (pressure_identity data.rapid k)
  simp only [inner_add_right,inner_smul_right,orth,mul_zero,add_zero,inner_zero_right] at eq
  change (⟪a k,velocity frequency (flux refDirection a) k⟫_ℂ).re = _
  rw [eq_neg_of_add_eq_zero_left eq,Complex.neg_re,exchange_row data S off]
  exact (Finset.sum_neg_distrib (exchange a k)).symm

/-- The nonlinearity conserves kinetic energy after truncation to any
finite set containing the support of the velocity. -/
theorem log_energy_cancel {a : Spectrum} (data : PhysicalData a)
    (S : Finset RefGrid) (off : ∀ k ∉ S, a k = 0) :
    ∑ k ∈ S, (⟪a k,velocity frequency (flux refDirection a) k⟫_ℂ).re = 0 := by
  change ∑ k ∈ S, inner ℝ (a k) (velocity frequency (flux refDirection a) k) = 0
  simp_rw [tri_row data S off]
  have cancel : (∑ k ∈ S, ∑ q ∈ S, triExchange a k q) =
      -∑ k ∈ S, ∑ q ∈ S, triExchange a k q := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => tri_swap data q k
  linarith only [cancel]

end PeriodicFlow
