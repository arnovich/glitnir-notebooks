import PeriodicFlow.ExactGrowth
import PeriodicFlow.ExactResidual
import PeriodicFlow.FullPhysical

/-! The trial and defect are stored after division by frequency. Restore
their velocity coefficients before taking homogeneous Sobolev norms.
Every sum below is supported on finitely many Fourier modes. -/
noncomputable section
namespace PeriodicFlow
open Real

/-- Homogeneous Sobolev norm with spatial-average Fourier coefficients
and the volume of the three-torus of side length 2π. -/
def fourierSobolev (j : ℕ) (v : Spectrum) :=
  √((2*π)^3 * ∑' k, frequency k ^ (2*j) * ‖v k‖^2)

private theorem strip_square (j : ℕ) (f : ℤ → ℝ) {k : RefGrid} (h : inStrip k) :
    frequency k ^ (2*j) * ‖velocity frequency (stripField f) k‖^2 =
      bandRate (k 0*k 1)^j * (f (k 0*k 1))^2 / 4 := by
  have ne : frequency k ≠ 0 := by
    intro hz
    have hr := strip_rate h
    rw [hz,bandRate] at hr
    linarith only [hr,sq_nonneg ((k 0 * k 1 : ℤ):ℝ)]
  rw [pow_mul,strip_rate h,velocity,stripField,ite_eq_left h,stripUnit,
    smul_comm (frequency k),smul_inv_smul₀ ne,norm_smul,Real.norm_eq_abs,
    EuclideanSpace.single,PiLp.norm_single,norm_div,norm_mul,Complex.norm_intCast,
    Complex.norm_I,Complex.norm_ofNat,mul_pow,sq_abs]
  rcases h.1 with h | h <;> rw [h] <;> norm_num <;> ring

private theorem strip_sobolev_sum (j : ℕ) {n : ℕ} {f : ℤ → ℝ}
    (off : ∀ i ∉ bandKeys n, f i = 0) :
    HasSum (fun k => frequency k ^ (2*j) * ‖velocity frequency (stripField f) k‖^2)
      ((∑ i ∈ bandKeys n, bandRate i ^ j * (f i)^2)/2) := by
  let a := fun i : ℤ => (![i,1,0] : RefGrid)
  let b := fun i : ℤ => (![-i,-1,0] : RefGrid)
  have ainj : Function.Injective a := fun _ _ h => by simpa [a] using congrFun h 0
  have binj : Function.Injective b := fun _ _ h => by simpa [b] using congrFun h 0
  have dis : Disjoint ((bandKeys n).image a) ((bandKeys n).image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hk'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hk'
    simpa [a,b] using congrFun hl 1
  let F := fun k => frequency k ^ (2*j) * ‖velocity frequency (stripField f) k‖^2
  have supp : ∀ k ∉ stripKeys n, F k = 0 :=
    fun k hk => by simp [F,velocity,strip_support off k hk]
  have sum : HasSum F (∑ k ∈ stripKeys n, F k) := hasSum_sum_of_ne_finset_zero supp
  change HasSum F (∑ k ∈ (bandKeys n).image a ∪ (bandKeys n).image b, F k) at sum
  rw [Finset.sum_union dis,Finset.sum_image ainj.injOn,Finset.sum_image binj.injOn,
    ← Finset.sum_add_distrib] at sum
  rw [Finset.sum_div]
  convert sum using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [strip_square j f (k := a i) (by simp [a,inStrip]),
    strip_square j f (k := b i) (by simp [b,inStrip])]
  simp [a,b]
  ring

private theorem axis_sobolev_sum (a t : ℝ) :
    HasSum (fun k => (exp (-t) * ‖axisWave 0 1 1 a k‖)^2) ((a*exp (-t))^2/2) := by
  have ne : axisKey 0 1 ≠ axisKey 0 (-1) := by decide +kernel
  have off : ∀ k ∉ ({axisKey 0 1,axisKey 0 (-1)} : Finset RefGrid),
      (exp (-t) * ‖axisWave 0 1 1 a k‖)^2 = 0 := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [axisWave,axisMode,hk.1,hk.2]
  have sum : HasSum (fun k => (exp (-t) * ‖axisWave 0 1 1 a k‖)^2)
      (∑ k ∈ ({axisKey 0 1,axisKey 0 (-1)} : Finset RefGrid),
        (exp (-t) * ‖axisWave 0 1 1 a k‖)^2) := hasSum_sum_of_ne_finset_zero off
  rw [Finset.sum_pair ne] at sum
  convert sum using 1
  simp [axisWave,axisMode,ne,ne.symm,EuclideanSpace.single,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,div_pow,sq_abs]
  ring

private theorem full_sobolev_sum (a : ℝ) (n j : ℕ) (t : ℝ) :
    HasSum (fun k => frequency k ^ (2*j) * ‖velocity frequency (fullPath a n t) k‖^2)
      ((a*exp (-t))^2/2 + verticalNorm a n j t ^ 2/2) := by
  let f := fun i => shearSum a n i t
  have off : ∀ i ∉ bandKeys n, f i = 0 := fun i hi => shear_sum_off_band a n i hi t
  rw [verticalNorm,sq_sqrt (Finset.sum_nonneg fun i _ => by unfold bandRate; positivity)]
  refine ((axis_sobolev_sum a t).add (strip_sobolev_sum j off)).congr_fun fun k => ?_
  by_cases h : axisWave 0 1 1 a k = 0
  · simp [fullPath,orderPath,stripTrial,f,velocity,h]
  have freq : frequency k = 1 := by simpa using axis_support 0 1 1 a (by norm_num) k h
  have zero : stripField f k = 0 := by
    by_cases inside : inStrip k
    · have hk : k ≠ axisKey 0 1 ∧ k ≠ axisKey 0 (-1) := by
        constructor <;> rintro rfl <;> simp [inStrip,axisKey] at inside
      exact (h (by simp [axisWave,axisMode,hk.1,hk.2])).elim
    simp [stripField,inside]
  change frequency k ^ (2*j) *
    ‖velocity frequency (exp (-t) • axisWave 0 1 1 a + stripField f) k‖^2 = _
  simp [velocity,zero,freq,norm_smul,Real.norm_of_nonneg (exp_pos _).le]

theorem shearSobolev_exact (a : ℝ) (n j : ℕ) (t : ℝ) :
    shearSobolev a n j t = fourierSobolev j (velocity frequency (fullPath a n t)) := by
  rw [shearSobolev,fourierSobolev,(full_sobolev_sum a n j t).tsum_eq,
    ← sqrt_mul (by positivity)]
  congr 1
  ring

theorem exactResidual_exact (a : ℝ) (n : ℕ) (t : ℝ) :
    exactResidual a n t = fourierSobolev 3
      (velocity frequency (residualDefect (fullPath a n t) (stripSource a n t))) := by
  have off : ∀ i ∉ bandKeys (n+1), lastAction a n i t = 0 :=
    fun i hi => residual_off_band a n i hi t
  rw [exactResidual,fourierSobolev,fullPath,strip_defect,
    (strip_sobolev_sum 3 (f := fun i => lastAction a n i t) off).tsum_eq,
    ← sqrt_mul (by positivity)]
  congr 1
  ring

end PeriodicFlow
