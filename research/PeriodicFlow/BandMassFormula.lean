import PeriodicFlow.BandEmbedding
import PeriodicFlow.MultiAxis

/-! The two signs of the vertical band contribute equal norms. Their sum
cancels the sine factor of one half, and the horizontal wave is disjoint. -/
namespace PeriodicFlow

private theorem strip_pair_mass {n : ℕ} {u : Spectrum} {m : ℤ → ℝ}
    (off : ∀ k ∉ stripKeys n, u k = 0)
    (mode : ∀ k, inStrip k → ‖u k‖ = m (k 0 * k 1) / 2) :
    mass u = ∑ j ∈ bandKeys n, m j := by
  let a := fun j : ℤ => (![j,1,0] : RefGrid)
  let b := fun j : ℤ => (![-j,-1,0] : RefGrid)
  have ainj : Function.Injective a := fun _ _ h => by simpa [a] using congrFun h 0
  have binj : Function.Injective b := fun _ _ h => by simpa [b] using congrFun h 0
  have dis : Disjoint ((bandKeys n).image a) ((bandKeys n).image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hk'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hk'
    simpa [a,b] using congrFun hj 1
  rw [mass,tsum_eq_sum (s := stripKeys n) (fun k hk => by rw [off k hk,norm_zero])]
  change (∑ k ∈ (bandKeys n).image a ∪ (bandKeys n).image b, ‖u k‖) = _
  rw [Finset.sum_union dis,Finset.sum_image ainj.injOn,Finset.sum_image binj.injOn,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mode (a j) (by simp [a,inStrip]),mode (b j) (by simp [b,inStrip])]
  simp [a,b]

private theorem strip_length {k : RefGrid} (h : inStrip k) :
    frequency k = Real.sqrt (1 + ((k 0 * k 1 : ℤ):ℝ)^2) := by
  rw [← Real.sqrt_sq (frequency_nonneg k),strip_rate h,bandRate]

private theorem strip_norm (f : ℤ → ℝ) {k : RefGrid} (h : inStrip k) :
    ‖stripField f k‖ = |f (k 0 * k 1)| / frequency k / 2 := by
  rw [stripField,ite_eq_left h,norm_smul,Real.norm_eq_abs,stripUnit,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (frequency_nonneg k)),
    EuclideanSpace.single,PiLp.norm_single,norm_div,norm_mul,Complex.norm_intCast,
    Complex.norm_I,Complex.norm_ofNat]
  rcases h.1 with h | h <;> rw [h] <;> norm_num <;> ring

theorem strip_mass {n : ℕ} {f : ℤ → ℝ} (off : ∀ j ∉ bandKeys n, f j = 0) :
    mass (stripField f) = ∑ j ∈ bandKeys n, |f j| / Real.sqrt (1 + (j:ℝ)^2) := by
  refine strip_pair_mass (m := fun j => |f j| / Real.sqrt (1 + (j:ℝ)^2))
    (strip_support off) (fun k h => ?_)
  rw [strip_norm f h,strip_length h]

theorem strip_mass_velocity {n : ℕ} {f : ℤ → ℝ} (off : ∀ j ∉ bandKeys n, f j = 0) :
    mass (velocity frequency (stripField f)) = ∑ j ∈ bandKeys n, |f j| := by
  refine strip_pair_mass (m := fun j => |f j|) (fun k hk => ?_) (fun k h => ?_)
  · simp [velocity,strip_support off k hk]
  have pos : 0 < frequency k := by rw [strip_length h]; positivity
  rw [velocity,norm_smul,Real.norm_of_nonneg pos.le,strip_norm f h]
  field_simp

theorem strip_total_mass (a t : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    mass (velocity frequency (Real.exp (-t) • axisWave 0 1 1 a +
      stripField (fun j => shearSum a n j t))) = fullMass a n t := by
  let S := axisWave 0 1 1 a
  let v := fun j => shearSum a n j t
  let U := velocity frequency (stripField v)
  have off : ∀ j ∉ bandKeys n, v j = 0 := fun j hj => shear_sum_off_band a n j hj t
  have supp : ∀ k ∉ stripKeys n, U k = 0 := fun k hk => by
    simp [U,velocity,strip_support off k hk]
  have sv : Summable fun k => ‖U k‖ :=
    summable_of_ne_finset_zero (s := stripKeys n) fun k hk => by simp [supp k hk]
  have ss : Summable fun k => ‖inverseWeight S k‖ := by
    apply summable_of_ne_finset_zero (s := {axisKey 0 1,axisKey 0 (-1)})
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [inverseWeight,S,axisWave,axisMode,hk.1,hk.2]
  have size : mass (inverseWeight S) = a := by
    simpa [S] using multi_axis_norm 0 1 (m := 1) (by norm_num) ha
  have split (k : RefGrid) :
      ‖velocity frequency (Real.exp (-t) • S + stripField v) k‖ =
        Real.exp (-t) * ‖inverseWeight S k‖ + ‖U k‖ := by
    by_cases h : S k = 0
    · simp [U,velocity,inverseWeight,h]
    have freq : frequency k = 1 := by
      simpa using axis_support 0 1 1 a (by norm_num) k h
    have zero : stripField v k = 0 := by
      by_cases inside : inStrip k
      · have hk : k ≠ axisKey 0 1 ∧ k ≠ axisKey 0 (-1) := by
          constructor <;> rintro rfl <;> simp [inStrip,axisKey] at inside
        exact (h (by simp [S,axisWave,axisMode,hk.1,hk.2])).elim
      simp [stripField,inside]
    simp [U,velocity,inverseWeight,zero,freq,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  change mass (velocity frequency (Real.exp (-t) • S + stripField v)) = _
  unfold mass
  simp_rw [split]
  rw [(ss.mul_left _).tsum_add sv,tsum_mul_left,← mass,← mass,size]
  have total : mass U = ∑ j ∈ bandKeys n, |v j| := strip_mass_velocity off
  rw [total,mul_comm]
  rfl

end PeriodicFlow
