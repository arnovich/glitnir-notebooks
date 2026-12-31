import PeriodicFlow.AnnulusPair

/-! The transfer lost to a radial gap has size O(h^(3/2)) times the
geometric mean of enstrophy and palinstrophy and the initial velocity bound. -/
namespace PeriodicFlow
open Set

variable {N T t h : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

/-- The bound uses the energy at cutoff N. The shell geometry saves
an entire power of h in the squared estimate. -/
theorem annulus_flow_sq (cut : LogCut N T Z z g) (data : PhysicalData Z)
    (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) T) (hh : 1 ≤ h) :
    (residenceTransfer N z t - farFlow N z h t)^2 ≤
      10000*h^3*logKinetic N Z*viscRate N z t*residenceViscosity N z t := by
  let S := (log_finite N).toFinset
  let V := velocity frequency (z t)
  have support (k : RefGrid) (hk : k ∉ S) : V k = 0 := by
    have out : N < frequency k :=
      lt_of_not_ge (fun bad => hk ((log_finite N).mem_toFinset.mpr bad))
    simp [V, velocity, cut.support t ht k out]
  have en : 0 ≤ logKinetic N Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have energy : (∑ k ∈ S, ‖V k‖ ^ 2) ≤ Real.sqrt (logKinetic N Z) ^ 2 := by
    rw [Real.sq_sqrt en]
    exact cut.decay data hn t ht
  have bound := annulus_products hh support energy
  rw [Real.sq_sqrt en] at bound
  refine le_trans ?_ bound
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  change |triFlow N z (fun k => frequency k ^ 2) t - _| ≤ _
  rw [tri_gap cut data hn ht, farFlow, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  exact annulus_pair (cut.physical data hn t ht) hh k q

/-- A pointwise estimate for the discarded signed transfer, uniform in
dyadic cutoff and in the choice of a gap h ≥ 1. -/
theorem annulus_flow {n : ℕ} (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 1 ≤ h) :
    |residenceTransfer (2^n) z t - farFlow (2^n) z h t| ≤
      100*h*Real.sqrt h*mass Z*Real.sqrt (viscRate (2^n) z t)*
        Real.sqrt (residenceViscosity (2^n) z t) := by
  have hn := zero_le_one.trans hh
  have zn := mass_nonneg Z
  have dn := visc_rate_nonneg (2^n) z t
  have pn : 0 ≤ residenceViscosity (2^n) z t :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
  have cap : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  refine (annulus_flow_sq cut data (by positivity) ht hh).trans ?_
  calc
    _ ≤ 10000*h^3*mass Z^2*viscRate (2^n) z t*residenceViscosity (2^n) z t := by gcongr
    _ = _ := by
      simp only [mul_pow,Real.sq_sqrt pn,Real.sq_sqrt dn,Real.sq_sqrt hn]
      ring

end PeriodicFlow
