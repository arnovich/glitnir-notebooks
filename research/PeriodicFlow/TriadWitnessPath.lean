import PeriodicFlow.FarBound
import PeriodicFlow.LogExist
import PeriodicFlow.TriadWitness

/-! No universal bound of the form C m² times viscous loss on every
initial window follows from kinetic energy and initial Fourier mass.
The Galerkin paths are exact. The data and window depend on the cutoff. -/
namespace PeriodicFlow
open Filter Set
open scoped Topology

private theorem witness_short_window {N h A : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut N 1 Z z g) (start : A * viscRate N z 0 < farFlow N z h 0) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) t, A * viscLoss N z s < farWork N z h s := by
  have a : ContinuousOn (fun s => A * viscRate N z s) (Icc 0 1) :=
    continuousOn_const.mul (visc_rate_cont cut)
  have b := far_cont cut h
  have pos : ∀ᶠ s in 𝓝[≥] (0:ℝ), 0 < farFlow N z h s - A * viscRate N z s := by
    have d := (b.sub a).continuousWithinAt (left_mem_Icc.mpr zero_le_one)
    exact (d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)).eventually_const_lt
      (sub_pos.mpr start)
  obtain ⟨t,ht,good⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp pos
  refine ⟨min t 1,⟨lt_min ht zero_lt_one,min_le_right _ _⟩,?_⟩
  intro s hs
  have sub : Icc (0:ℝ) s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right (le_min_iff.mp hs.2).2
  rw [farWork,viscLoss,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hs.1 (a.mono sub) (b.mono sub) ?_ ⟨0,left_mem_Icc.mpr hs.1.le,start⟩
  intro r hr
  exact (sub_pos.mp (good ⟨hr.1.le,hr.2.trans (le_min_iff.mp hs.2).1⟩)).le

/-- At every sufficiently fine cutoff 2^m take the triad at scale m³.
Its initial signed work rate is 96 m⁹ and its viscous rate is 100 m⁶.
The resulting strict rate comparison persists on a positive initial
window. No lower bound uniform in m is asserted for the window length. -/
theorem triad_witness_short (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∃ Z z g, PhysicalData Z ∧ LogCut (2^m) 1 Z z g ∧
      mass Z = 6 ∧ logKinetic (2^m) Z = 6 ∧
      C * (m : ℝ)^2 * viscRate (2^m) z 0 < farFlow (2^m) z (Real.sqrt m) 0 ∧
      ∃ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) t, C * (m : ℝ)^2 * viscLoss (2^m) z s <
        farWork (2^m) z (Real.sqrt m) s := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ) < 1 / 5),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (100*C),
    eventually_ge_atTop (1:ℕ)] with m small large hm
  have hn : 0 < m^3 := pow_pos hm 3
  have cut : 5 * ((m^3 : ℕ) : ℝ) ≤ 2^m := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at small
    push_cast
    linarith
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have gap : Real.sqrt m < 2 * ((m^3 : ℕ) : ℝ) := by
    push_cast
    have cube : (m:ℝ) ≤ (m:ℝ)^3 := le_self_pow₀ one (by decide)
    have root : Real.sqrt m ≤ (m:ℝ) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
    linarith
  have data := triad_witness_data hn 1
  obtain ⟨z,g,path⟩ := log_exists data (by positivity : 0 < (2:ℝ)^m) zero_le_one
  have strict : C * (m : ℝ)^2 * viscRate (2^m) z 0 < farFlow (2^m) z (Real.sqrt m) 0 := by
    obtain ⟨f,d⟩ := triad_witness_initial hn cut (Real.sqrt_nonneg _) gap path
    rw [f,d]
    push_cast
    have coeff : 100*C < 96*(m:ℝ) := by linarith
    linarith only [mul_lt_mul_of_pos_right coeff (by positivity : 0 < (m:ℝ)^8)]
  refine ⟨_,z,g,data,path,?_,?_,strict,witness_short_window path strict⟩
  · norm_num [triad_witness_mass hn]
  · norm_num [triad_witness_kinetic hn cut]

end PeriodicFlow
