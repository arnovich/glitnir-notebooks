import PeriodicFlow.ResidualFlux

/-! A trial and its forcing on any finite set of lattice frequencies.
The nonlinear residual is evaluated on the whole set of possible outputs,
including sums that lie outside the retained set. -/

noncomputable section
namespace PeriodicFlow
open Set

def sumSupport (S : Finset RefGrid) : Finset RefGrid :=
  S ∪ (S ×ˢ S).image (fun p => p.1 + p.2)

structure FiniteTrial (S : Finset RefGrid) (z g : ℝ → Spectrum) : Prop where
  support : ∀ t k, k ∉ S → z t k = 0
  source : ∀ t k, k ∉ S → g t k = 0
  continuous : ∀ k, Continuous (fun t => z t k)
  forcing : ∀ k, Continuous (fun t => g t k)
  eqn : ∀ k t, HasDerivAt (fun s => z s k) (g t k - (frequency k ^ 2) • z t k) t

private theorem finite_regular (S : Finset RefGrid) (T : ℝ) (z : ℝ → Spectrum)
    (hc : ∀ k, Continuous (fun t => z t k)) (hz : ∀ t k, k ∉ S → z t k = 0) :
    Regular T z := by
  choose b bound using fun k => (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hc k).continuousOn
  refine ⟨fun k => (hc k).continuousOn, fun k => if k ∈ S then |b k| else 0,
    fun k => by dsimp only; split <;> first | exact abs_nonneg _ | exact le_rfl, ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := S) fun k hk => ite_eq_right hk
  intro t ht k
  dsimp only
  split
  · exact (bound k t ht).trans (le_abs_self _)
  next hk => rw [hz t k hk, norm_zero]

variable {S : Finset RefGrid} {z g : ℝ → Spectrum}

theorem FiniteTrial.path (hz : FiniteTrial S z g) (T : ℝ) : ResidualPath T z g := by
  refine ⟨finite_regular S T z hz.continuous hz.support, finite_regular S T _ ?_ ?_,
    finite_regular S T _ ?_ ?_, finite_regular S T g hz.forcing hz.source,
    fun k t _ => hz.eqn k t⟩
  · exact fun k => (hz.continuous k).const_smul (frequency k)
  · intro t k hk
    rw [velocity, hz.support _ _ hk, smul_zero]
  · exact fun k => (hz.continuous k).const_smul (frequency k ^ 2)
  intro t k hk
  rw [hz.support _ _ hk, smul_zero]

theorem FiniteTrial.size (hz : FiniteTrial S z g) (t : ℝ) :
    mass (velocity frequency (z t)) = ∑ k ∈ S, ‖velocity frequency (z t) k‖ := by
  apply tsum_eq_sum
  intro k hk
  rw [velocity, hz.support _ _ hk, smul_zero, norm_zero]

theorem finite_flux_eval {a : Spectrum} (ha : ∀ p ∉ S, a p = 0) (k : RefGrid) :
    flux refDirection (velocity frequency a) k = (-Complex.I) •
      ∑ p ∈ S, weightedPair refDirection (velocity frequency a) (velocity frequency a) k p := by
  rw [flux, bilinear, tsum_eq_sum (s := S)]
  intro p hp
  simp [weightedPair, velocity, ha p hp, leray]

theorem FiniteTrial.flux_eval (hz : FiniteTrial S z g) (t : ℝ) (k : RefGrid) :
    flux refDirection (velocity frequency (z t)) k = (-Complex.I) •
      ∑ p ∈ S, weightedPair refDirection (velocity frequency (z t)) (velocity frequency (z t)) k p :=
  finite_flux_eval (hz.support t) k

theorem FiniteTrial.defect_zero (hz : FiniteTrial S z g) (t : ℝ) (k : RefGrid)
    (hk : k ∉ sumSupport S) : residualDefect (z t) (g t) k = 0 := by
  have outside : k ∉ S := fun h => hk (Finset.mem_union.mpr (Or.inl h))
  rw [residualDefect, Pi.sub_apply, hz.source t k outside, sub_zero, hz.flux_eval t k]
  suffices (∑ p ∈ S, weightedPair refDirection (velocity frequency (z t))
      (velocity frequency (z t)) k p) = 0 by rw [this, smul_zero]
  refine Finset.sum_eq_zero fun p hp => ?_
  have miss : k - p ∉ S := by
    intro h
    apply hk
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨(p, k - p), Finset.mem_product.mpr ⟨hp, h⟩, add_sub_cancel _ _⟩))
  simp [weightedPair, velocity, hz.support t _ miss, leray]

theorem FiniteTrial.defect (hz : FiniteTrial S z g) (t : ℝ) :
    mass (residualDefect (z t) (g t)) =
      ∑ k ∈ sumSupport S, ‖residualDefect (z t) (g t) k‖ := by
  exact tsum_eq_sum fun k hk => by rw [hz.defect_zero t k hk, norm_zero]

end PeriodicFlow
