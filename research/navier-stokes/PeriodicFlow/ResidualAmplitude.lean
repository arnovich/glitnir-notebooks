import PeriodicFlow.Residual

/-! A uniform velocity bound for restarting any evolution on a prefix
of a certified comparison interval. -/
namespace PeriodicFlow
open Set MeasureTheory

theorem ResidualPath.restrict {S T : ℝ} {z g : ℝ → Spectrum} (hz : ResidualPath T z g)
    (hST : S ≤ T) : ResidualPath S z g := by
  have cut {v : ℝ → Spectrum} (hv : Regular T v) : Regular S v := by
    have sub := Icc_subset_Icc (le_refl (0 : ℝ)) hST
    obtain ⟨f, hf, hs, hb⟩ := hv.dom
    exact ⟨fun k => (hv.cont k).mono sub, f, hf, hs, fun t ht => hb t (sub ht)⟩
  exact ⟨cut hz.reg, cut hz.vel, cut hz.lap, cut hz.forcing, fun k s hs =>
    hz.eqn k s ⟨hs.1, hs.2.trans_le hST⟩⟩

private theorem prefix_integral {t T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (pos : ∀ s, 0 ≤ f s) (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, f s) ≤ ∫ s in (0 : ℝ)..T, f s :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Filter.Eventually.of_forall pos)
    (hf.intervalIntegrable_of_Icc (ht.1.trans ht.2))

/-- The gap below unit error allows the full dissipation to be absorbed. -/
private theorem reference_growth {S M : ℝ} {u z g : ℝ → Spectrum}
    (hu : Evolution refDirection frequency S u) (hz : ResidualPath S z g)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) (near : mass (u s - z s) ≤ M) :
    mass (flux refDirection (velocity frequency (u s))) ≤
      2 * (mass (velocity frequency (z s)) ^ 2 / 2) +
      M * (drag frequency (u s) + drag frequency (z s)) := by
  let w := fun t => u t - z t
  have lap : Regular S (fun t k => frequency k ^ 2 • w t k) := by
    simp only [w, Pi.sub_apply, smul_sub]
    exact hu.lap.sub hz.lap
  have hd := summable_drag frequency w lap s hs
  have triangle : drag frequency (w s) ≤ drag frequency (u s) + drag frequency (z s) := by
    have su := summable_drag frequency _ hu.lap s hs
    have sz := summable_drag frequency _ hz.lap s hs
    unfold drag
    rw [← su.tsum_add sz]
    refine hd.tsum_le_tsum (fun k => ?_) (su.add sz)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)
  obtain ⟨hb, hi⟩ := interpolate_modes frequency (w s) frequency_nonneg
    ((hu.reg.sub hz.reg).series s hs) hd
  have sqb := pow_le_pow_left₀ (mass_nonneg _) hi 2
  rw [Real.sq_sqrt (mul_nonneg (mass_nonneg _) (drag_nonneg _ _))] at sqb
  have bound := sqb.trans (mul_le_mul near triangle (drag_nonneg _ _)
    ((mass_nonneg _).trans near))
  let v := velocity frequency (z s)
  let b := velocity frequency (w s)
  have ha := hz.vel.series s hs
  have pair : mass (bilinear refDirection v v) ≤ mass v ^ 2 / 2 := by
    rw [sq]
    exact (convolution_bound refDirection v v ref_direction_unit ha ha).2.2
  have eq : velocity frequency (u s) = v + b := by
    funext k
    simp only [v, b, w, velocity, Pi.add_apply, Pi.sub_apply, smul_sub, add_sub_cancel]
  rw [eq]
  refine (flux_add_bound refDirection v b ref_direction_unit ha hb).trans ?_
  change mass b ^ 2 ≤ _ at bound
  change _ ≤ 2 * (mass v ^ 2 / 2) + _
  linarith only [pair, bound, sq_nonneg (mass v - mass b)]

private theorem reference_drag {S M C Z : ℝ} {u z g : ℝ → Spectrum}
    (hu : Evolution refDirection frequency S u) (hz : ResidualPath S z g)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S)
    (near : ∀ s ∈ Icc (0 : ℝ) S, mass (u s - z s) ≤ M) (small : M < 1)
    (cost : (∫ s in (0 : ℝ)..t, mass (velocity frequency (z s)) ^ 2 / 2) ≤ C)
    (base : (∫ s in (0 : ℝ)..t, drag frequency (z s)) ≤ Z) :
    (∫ s in (0 : ℝ)..t, drag frequency (u s)) ≤ (mass (u 0) + 2 * C + Z) / (1 - M) := by
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have hf := hu.vel.accel refDirection ref_direction_unit
  have bal := spectral_balance frequency u _ hu.reg hf hu.lap hu.eqn t ht
  have ck : ContinuousOn (fun s => mass (velocity frequency (z s)) ^ 2 / 2) (Icc 0 S) :=
    (hz.vel.total.pow 2).div_const 2
  have ik := (ck.mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have iu := ((continuous_drag frequency _ hu.lap).mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have iz := ((continuous_drag frequency _ hz.lap).mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have cmp := intervalIntegral.integral_mono_on ht.1
    ((hf.total.mono sub).intervalIntegrable_of_Icc ht.1)
    ((ik.const_mul 2).add ((iu.add iz).const_mul M))
    (fun s hs => reference_growth hu hz s (sub hs) (near s (sub hs)))
  rw [intervalIntegral.integral_add (ik.const_mul 2) ((iu.add iz).const_mul M),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add iu iz] at cmp
  have pos : 0 ≤ ∫ s in (0 : ℝ)..t, drag frequency (z s) :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => drag_nonneg _ _)
  rw [le_div_iff₀ (sub_pos.mpr small)]
  linarith only [mass_nonneg (u t), bal, cmp, cost, (mul_le_of_le_one_left pos small.le).trans base]

/-- Every solution starting at a stays uniformly bounded up to its own
endpoint when that endpoint lies inside the comparison interval. -/
theorem residual_amplitude {T x C D : ℝ} {a : Spectrum} {z g : ℝ → Spectrum}
    (hT : 0 ≤ T) (hz : ResidualPath T z g) (init : mass (a - z 0) ≤ x)
    (cost : (∫ s in (0 : ℝ)..T, mass (velocity frequency (z s)) ^ 2 / 2) ≤ C)
    (budget : (∫ s in (0 : ℝ)..T, mass (residualDefect (z s) (g s))) ≤ D)
    (ok : (x + D) * Real.exp C < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℝ) (u : ℝ → Spectrum), S ≤ T →
      Evolution refDirection frequency S u → u 0 = a →
      ∀ t ∈ Icc (0 : ℝ) S, mass (velocity frequency (u t)) ≤ K := by
  let M := (x + D) * Real.exp C
  let Z := ∫ s in (0 : ℝ)..T, drag frequency (z s)
  let Y := (mass a + 2 * C + Z) / (1 - M)
  refine ⟨mass (velocity frequency a) * Real.exp Y, mul_nonneg (mass_nonneg _) (Real.exp_pos _).le, ?_⟩
  intro S u hST hu h0 t ht
  have hs : S ∈ Icc (0 : ℝ) T := ⟨ht.1.trans ht.2, hST⟩
  have cut := hz.restrict hST
  have ck : ContinuousOn (fun s => mass (velocity frequency (z s)) ^ 2 / 2) (Icc 0 T) :=
    (hz.vel.total.pow 2).div_const 2
  have cap (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :=
    (prefix_integral ck (fun _ => by positivity) hr).trans cost
  have force := (prefix_integral hz.residual.total (fun _ => mass_nonneg _) hs).trans budget
  have near := residual_error_of_cost hu cut (by rw [h0]; exact init) (cap S hs) force ok
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hST⟩
  have base : (∫ s in (0 : ℝ)..t, drag frequency (z s)) ≤ Z :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 htT.2
      (Filter.Eventually.of_forall (fun _ => drag_nonneg _ _))
      ((continuous_drag frequency z hz.lap).intervalIntegrable_of_Icc hT)
  have bd := reference_drag hu cut t ht near ok (cap t htT) base
  refine (amplitude_bound ref_direction_unit frequency_nonneg ref_length_add hu t ht).trans ?_
  rw [h0] at bd ⊢
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr bd) (mass_nonneg _)

end PeriodicFlow
