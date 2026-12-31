import PeriodicFlow.NoBlowup

/-! Reconstruction on a finite slab. A segment that extends past the
candidate singular time supplies physical continuation there, without
requiring a global Fourier solution. -/
namespace PeriodicFlow
open Set
open scoped ContDiff InnerProductSpace

/-- Smooth real fields through both endpoints, with zero spatial means and
classical velocity uniqueness against every competitor on each prefix. -/
structure LogSlab (start : Wind) (S : ℝ) (v : ℝ → Wind) (p : ℝ → Scalar) : Prop where
  trace : v 0 = start
  realVelocity : ∀ t ∈ Icc (0:ℝ) S, ∀ x j, (v t x j).im = 0
  realPressure : ∀ t ∈ Icc (0:ℝ) S, ∀ x, (p t x).im = 0
  zeroMean : ∀ t ∈ Icc (0:ℝ) S, ∀ b : Place, (∫ x in cell b, v t x) = 0
  gauge : ∀ t ∈ Icc (0:ℝ) S, ∀ b : Place, (∫ x in cell b, p t x) = 0
  smoothVelocity : ContDiffOn ℝ ∞ (fun z : ℝ × Place => v z.1 z.2) (Icc 0 S ×ˢ univ)
  smoothPressure : ContDiffOn ℝ ∞ (fun z : ℝ × Place => p z.1 z.2) (Icc 0 S ×ˢ univ)
  solves : ∀ t ∈ Icc (0:ℝ) S, ClassicalFlow t v p
  momentum : ∀ t ∈ Icc (0:ℝ) S, ∀ x, HasDerivWithinAt (fun s => v s x)
    (rhs (v t) (p t) x) (Icc 0 S) t
  unique : ∀ t ∈ Icc (0:ℝ) S, ∀ (w : ℝ → Wind) (q : ℝ → Scalar),
    ClassicalFlow t w q → w 0 = start → EqOn v w (Icc 0 t)

/-- The physical solution continues strictly beyond the stated time. -/
def LogRegular (Z : Spectrum) (T : ℝ) : Prop :=
  ∃ S > T, ∃ v p, LogSlab (field Z) S v p

variable {Z : Spectrum} {u : ℝ → Spectrum} {S T : ℝ}

private theorem segment_div (segment : Segment refDirection frequency S u)
    (hx : Solenoidal (u 0)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
    Solenoidal (velocity frequency (u t)) := by
  intro k
  rw [velocity, ← innerSL_apply_apply, ContinuousLinearMap.map_smul_of_tower,
    innerSL_apply_apply]
  suffices ⟪refVector k, u t k⟫_ℂ = 0 by rw [this, smul_zero]
  have seg := segment.restrict ht.2
  apply heat_zero_mode (z := fun s => ⟪refVector k, u s k⟫_ℂ) ht.1 (frequency k ^ 2)
    (continuousOn_const.inner (seg.smooth.base.cont k)) (hx k)
  intro s hs
  have h := HasDerivAt.inner ℂ (hasDerivAt_const s (refVector k)) (seg.eqn k s hs)
  have ha := seg.smooth.velocities.base.series s (Ioo_subset_Icc_self hs)
  have hv := transverse_flux _ ha k
  rw [inner_zero_left, add_zero, inner_sub_right, hv, zero_sub,
    ← innerSL_apply_apply, ContinuousLinearMap.map_smul_of_tower, innerSL_apply_apply] at h
  exact h

theorem log_physical_data (data : PhysicalData Z) (segment : Segment refDirection frequency S u)
    (init : u 0 = inverseWeight Z) (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
    PhysicalData (velocity frequency (u t)) := by
  have hz : PhysicalData (u 0) := by
    rw [init]
    exact inverse_data (x := mass (inverseWeight Z))
      ⟨data.rapid, data.real, data.div, data.mean, le_rfl⟩
  exact ⟨segment.smooth.velocities.atTime frequency_nonneg t ht,
    segment_real_velocity segment hz.real ht, segment_div segment hz.div t ht,
    by simp [velocity, frequency_zero]⟩

private theorem segment_momentum (hs : 0 < S) (segment : Segment refDirection frequency S u)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) (x : Place) :
    HasDerivWithinAt (fun s => flowField u s x)
      (rhs (flowField u t) (flowPressure u t) x) (Icc 0 S) t := by
  unfold rhs flowField flowPressure
  rw [← physical_rhs (segment.smooth.velocities.atTime frequency_nonneg t ht)]
  have he := segment.evolution ref_direction_unit frequency_nonneg ref_length_add
  refine derivative_closed hs (field_continuous he.vel x)
    (field_continuous (he.velFlux.sub he.velLap) x) (fun s h => ?_) t ht
  refine field_derivative he.vel (he.velFlux.sub he.velLap) ?_ h x
  intro k a ha
  convert (segment.eqn k a ha).const_smul (frequency k) using 1
  · rfl
  simp only [velocity, Pi.sub_apply, smul_sub]
  rw [smul_comm (frequency k) (frequency k ^ 2)]

private theorem segment_classical (hs : 0 < S) (segment : Segment refDirection frequency S u)
    (data : ∀ t ∈ Icc (0:ℝ) S, PhysicalData (velocity frequency (u t)))
    (T : ℝ) (ht : T ∈ Icc (0:ℝ) S) :
    ClassicalFlow T (flowField u) (flowPressure u) := by
  have he := (segment.restrict ht.2).evolution ref_direction_unit frequency_nonneg ref_length_add
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  constructor
  · intro t hT
    have hd := data t (sub hT)
    exact ⟨spatial_smooth hd.rapid, pressure_smooth hd.rapid, spatial_periodic _,
      pressure_periodic hd.rapid, div_field hd.rapid hd.div⟩
  · unfold flowField
    exact continuous_reconstruction (a := fun s => velocity frequency (u s)) he.vel
  · intro t hT x
    exact (segment_momentum hs segment t (sub (Ioo_subset_Icc_self hT)) x).hasDerivAt
      (Icc_mem_nhds hT.1 (hT.2.trans_le ht.2))
  · have hc := continuous_reconstruction (a := fun s => acceleration (velocity frequency (u s)))
      (he.velFlux.sub he.velLap)
    apply (hc.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))).congr
    intro z hz
    change rhs (flowField u z.1) (flowPressure u z.1) z.2 = _
    unfold rhs flowField flowPressure
    exact (physical_rhs (data z.1 (sub (Ioo_subset_Icc_self hz.1))).rapid z.2).symm

theorem log_slab (data : PhysicalData Z) (hs : 0 < S)
    (segment : Segment refDirection frequency S u) (init : u 0 = inverseWeight Z) :
    LogSlab (field Z) S (flowField u) (flowPressure u) := by
  have physical := log_physical_data data segment init
  have solves := segment_classical hs segment physical
  have trace : flowField u 0 = field Z := by
    rw [flowField,init]
    congr 1
    funext k
    rw [velocity, inverseWeight]
    by_cases h : k = 0
    · simp [h,data.mean]
    exact smul_inv_smul₀ (mt (ref_length_zero k).mp h) _
  refine ⟨trace,?_,?_,?_,?_,?_,?_,solves,
    segment_momentum hs segment,?_⟩
  · intro t h x j
    have hd := physical t h
    exact real_synthesis _ hd.real (by simpa only [pow_zero, one_mul] using hd.rapid 0) x j
  · intro t h x
    exact pressure_real (physical t h).rapid (physical t h).real x
  · intro t h b
    exact field_integral (physical t h).rapid (physical t h).mean b
  · intro t h b
    exact pressure_integral (physical t h).rapid b
  · unfold flowField
    exact joint_closed (a := fun s => velocity frequency (u s)) (temporal_smooth segment) hs
  · unfold flowPressure
    exact pressure_closed (a := fun s => velocity frequency (u s)) (temporal_smooth segment) hs
  · intro t h w q hw h0
    exact physical_unique (solves t h) hw (trace.trans h0.symm)

theorem log_physical (data : PhysicalData Z) (ht : 0 < T) (lt : T < S)
    (segment : Segment refDirection frequency S u) (init : u 0 = inverseWeight Z) :
    LogRegular Z T :=
  ⟨S,lt,flowField u,flowPressure u,log_slab data (ht.trans lt) segment init⟩

end PeriodicFlow
