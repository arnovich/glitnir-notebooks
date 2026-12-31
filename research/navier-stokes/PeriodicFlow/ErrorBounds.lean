import PeriodicFlow.Amplitude
import PeriodicFlow.Barrier
import PeriodicFlow.Dissipation
import PeriodicFlow.Integrate

/-! Obtain the comparison hypothesis from the differential equation itself. -/

noncomputable section
namespace PeriodicFlow

open Set
variable {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem heat_velocity (r : G → ℝ) (a : G → E) (hs : ∀ k, a k ≠ 0 → r k = 1) (s : ℝ) :
    velocity r (heat a s) = heat a s := by
  funext k
  by_cases h : a k = 0
  · simp [velocity, heat, h]
  simp [velocity, hs k h]

theorem heat_lap (r : G → ℝ) (a : G → E) (hs : ∀ k, a k ≠ 0 → r k = 1) (s : ℝ) (k : G) :
    (r k ^ 2) • heat a s k = heat a s k := by
  by_cases h : a k = 0
  · simp [heat, h]
  simp [hs k h]

def errorPath (u : ℝ → G → E) (a : G → E) := fun s => u s - heat a s

variable [AddCommGroup G] [DecidableEq G] [Countable G] [CompleteSpace E]
    {n : G → E} {r : G → ℝ} {T : ℝ} {u : ℝ → G → E}

omit [Countable G] [CompleteSpace E] in
theorem error_lap (hu : Evolution n r T u) (a : G → E)
    (hs : ∀ k, a k ≠ 0 → r k = 1) (ha : Summable fun k => ‖a k‖) :
    Regular T (fun s k => (r k ^ 2) • errorPath u a s k) := by
  simp only [errorPath, Pi.sub_apply, smul_sub, heat_lap r a hs]
  exact hu.lap.sub (Regular.heatFlow a ha T)

omit [Countable G] [CompleteSpace E] in
theorem error_deriv (hu : Evolution n r T u) (a : G → E)
    (hs : ∀ k, a k ≠ 0 → r k = 1) (k : G) (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun t => errorPath u a t k)
      (flux n (velocity r (u s)) k - (r k ^ 2) • errorPath u a s k) s := by
  have he : HasDerivAt (fun t => heat a t k) (-(heat a s k)) s := by
    simpa [heat] using ((hasDerivAt_id' s).neg.exp.smul_const (a k))
  convert (hu.eqn k s hs').sub he using 1
  · rfl
  simp only [errorPath, Pi.sub_apply, smul_sub, heat_lap r a hs]
  abel

theorem error_integral (hu : Evolution n r T u) (hn : ∀ k ≠ 0, ‖n k‖ = 1)
    (hr : ∀ k, 0 ≤ r k) (a : G → E) (hs : ∀ k, a k ≠ 0 → r k = 1)
    (ha : Summable fun k => ‖a k‖) {L R x : ℝ} (hR : 0 ≤ R) (hL : mass a ≤ L)
    (hB : mass (bilinear n a a) ≤ 5 * R / 7) (hx : mass (u 0 - a) ≤ x) :
    IntegratedControl L R x T (fun s => mass (errorPath u a s))
      (fun s => drag r (errorPath u a s)) := by
  have he : Regular T (errorPath u a) := hu.reg.sub (Regular.heatFlow a ha T)
  have hd := error_lap hu a hs ha
  have hf := hu.vel.accel n hn
  have h0 : heat a 0 = a := by ext; simp [heat]
  refine integrate_forcing hR he.total (continuous_drag r _ hd) hf.total
    (by simpa only [errorPath, h0] using hx)
    (spectral_balance r _ _ he hf hd (error_deriv hu a hs)) ?_
  intro s ht
  have eq : heat a s + velocity r (errorPath u a s) = velocity r (u s) := by
    have sub : velocity r (errorPath u a s) = velocity r (u s) - velocity r (heat a s) := by
      funext k
      simp only [velocity, errorPath, Pi.sub_apply, smul_sub]
    rw [sub, heat_velocity r a hs, add_sub_cancel]
  have est := flux_bound n a r (errorPath u a s) s L R hn hr ha hL hB
    (he.series s ht) (summable_drag r _ hd s ht)
  rwa [eq] at est

omit [Countable G] [CompleteSpace E] in
theorem full_drag (hu : Evolution n r T u) (a : G → E) (hs : ∀ k, a k ≠ 0 → r k = 1)
    (ha : Summable fun k => ‖a k‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, drag r (u s)) ≤ mass a +
      ∫ s in (0 : ℝ)..t, drag r (errorPath u a s) := by
  have hd := error_lap hu a hs ha
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have cy := ((continuous_drag r _ hd).mono sub).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) ht.1
  have hc : Continuous (fun s : ℝ => mass a * Real.exp (-1 * s)) := by fun_prop
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have cmp : (∫ s in (0 : ℝ)..t, drag r (u s)) ≤
      ∫ s in (0 : ℝ)..t, mass a * Real.exp (-1 * s) + drag r (errorPath u a s) := by
    refine intervalIntegral.integral_mono_on ht.1
      (((continuous_drag r _ hu.lap).mono sub).intervalIntegrable_of_Icc ht.1)
      (hi.add cy) ?_
    intro s hx
    have est := (mass_add _ _ ((heat_mass a s ha).1) (hd.series s (sub hx))).2
    have eq : heat a s + (fun k => (r k ^ 2) • errorPath u a s k) =
        fun k => (r k ^ 2) • u s k := by
      funext k
      simp only [Pi.add_apply, errorPath, Pi.sub_apply, smul_sub, heat_lap r a hs, add_sub_cancel]
    rw [eq, (heat_mass a s ha).2, mul_comm] at est
    simpa only [drag, mass, norm_smul, Real.norm_of_nonneg (sq_nonneg _), neg_one_mul] using est
  rw [intervalIntegral.integral_add hi cy] at cmp
  exact cmp.trans (add_le_add_left (by
    simpa using (heat_integral (t := t) (mass_nonneg a) zero_lt_one)) _)

end PeriodicFlow
