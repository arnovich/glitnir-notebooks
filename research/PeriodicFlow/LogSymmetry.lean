import PeriodicFlow.Galerkin
import PeriodicFlow.LogFinite

/-! Spherical truncation preserves the physical subspace. The reflected
path solves the same finite equation, so uniqueness propagates reality. -/
namespace PeriodicFlow
open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {N T : ℝ} {Z : Spectrum} {z g w h : ℝ → Spectrum}

private theorem truncated_increment (a : LogCut N T Z z g) (b : LogCut N T Z w h)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
    mass (g s - h s) ≤ (mass (velocity frequency (z s)) +
      mass (velocity frequency (w s))) / 2 * N * mass (z s - w s) := by
  have va := a.path.vel.series s hs
  have vb := b.path.vel.series s hs
  have vd := (a.path.vel.sub b.path.vel).series s hs
  have full := flux_difference _ _ ref_direction_unit va vb vd
  have source := (a.path.forcing.sub b.path.forcing).series s hs
  have fluxSum := ((a.path.vel.accel refDirection ref_direction_unit).sub
    (b.path.vel.accel refDirection ref_direction_unit)).series s hs
  have compare : mass (g s - h s) ≤ mass (flux refDirection (velocity frequency (z s)) -
      flux refDirection (velocity frequency (w s))) := by
    refine source.tsum_le_tsum (fun k => ?_) fluxSum
    simp only [Pi.sub_apply,a.source s hs,b.source s hs]
    split
    · exact le_rfl
    simp
  refine compare.trans (full.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by norm_num))
  have dd := (a.path.reg.sub b.path.reg).series s hs
  rw [mass, mass, ← tsum_mul_left]
  refine vd.tsum_le_tsum (fun k => ?_) (dd.mul_left N)
  simp only [velocity,Pi.sub_apply,← smul_sub,norm_smul,
    Real.norm_of_nonneg (frequency_nonneg _)]
  rcases le_or_gt (frequency k) N with inside|outside
  · exact mul_le_mul_of_nonneg_right inside (norm_nonneg _)
  simp [a.support s hs k outside,b.support s hs k outside]

theorem LogCut.unique (a : LogCut N T Z z g) (b : LogCut N T Z w h) (hn : 0 < N) :
    EqOn z w (Icc 0 T) := by
  let c := fun s => (mass (velocity frequency (z s)) + mass (velocity frequency (w s))) / 2 * N
  let d := fun s => z s - w s
  let f := fun s => g s - h s
  have hd : Regular T d := a.path.reg.sub b.path.reg
  have hf : Regular T f := a.path.forcing.sub b.path.forcing
  have lap : Regular T (fun s k => frequency k ^ 2 • d s k) := by
    simp only [d, Pi.sub_apply, smul_sub]
    exact a.path.lap.sub b.path.lap
  have deriv (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
      HasDerivAt (fun r => d r k) (f s k - frequency k ^ 2 • d s k) s := by
    convert (a.path.eqn k s hs).sub (b.path.eqn k s hs) using 1
    simp only [d,f,Pi.sub_apply,smul_sub]
    abel
  have hc : ContinuousOn c (Icc 0 T) :=
    ((a.path.vel.total.add b.path.vel.total).div_const 2).mul continuousOn_const
  have zero : mass (d 0) = 0 := by
    have eq : z 0 = w 0 := by funext k; rw [a.init,b.init]
    simp [d,eq,mass]
  intro t ht
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have pos (s : ℝ) (_ : s ∈ Icc (0:ℝ) t) : 0 ≤ c s :=
    mul_nonneg (div_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by norm_num)) hn.le
  have step (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      mass (d s) ≤ mass (d 0) + ∫ r in (0:ℝ)..s, c r * mass (d r) := by
    have bal := spectral_balance frequency d f hd hf lap deriv s (sub hs)
    have sub' := Icc_subset_Icc (le_refl (0:ℝ)) (sub hs).2
    have dragNN := intervalIntegral.integral_nonneg (μ := volume) hs.1
      (fun r _ => drag_nonneg frequency (d r))
    refine ((le_add_of_nonneg_right dragNN).trans bal).trans ?_
    exact add_le_add le_rfl (intervalIntegral.integral_mono_on hs.1
      ((hf.total.mono sub').intervalIntegrable_of_Icc hs.1)
      (((hc.mul hd.total).mono sub').intervalIntegrable_of_Icc hs.1)
      (fun r hr => truncated_increment a b r (sub' hr)))
  have cap := integral_comparison (mass_nonneg (d 0)) ht.1
    (hd.total.mono sub) (hc.mono sub) pos step
  rw [zero,zero_mul] at cap
  apply sub_eq_zero.mp
  funext k
  exact norm_le_zero_iff.mp (((hd.series t ht).le_tsum k (fun _ _ => norm_nonneg _)).trans cap)

private theorem opposite_frequency (k : RefGrid) : frequency (-k) = frequency k := by
  have eq : refVector (-k) = -refVector k := by ext; simp [refVector]
  rw [frequency,eq,norm_neg]
  rfl

private theorem mirror_regular (reg : Regular T z) :
    Regular T (fun s => mirror (z s)) := by
  obtain ⟨f,nn,ss,bound⟩ := reg.dom
  refine ⟨fun k => conjugateVec.continuous.comp_continuousOn (reg.cont (-k)),
    fun k => f (-k),fun k => nn (-k),(Equiv.neg RefGrid).summable_iff.mpr ss,?_⟩
  intro s hs k
  rw [mirror,conjugate_vec_norm]
  exact bound s hs (-k)

private theorem mirror_cut (cut : LogCut N T Z z g) (data : PhysicalData Z) :
    LogCut N T Z (fun s => mirror (z s)) (fun s => mirror (g s)) := by
  refine ⟨⟨mirror_regular cut.path.reg,?_,?_,mirror_regular cut.path.forcing,?_⟩,?_,?_,?_⟩
  · have h := mirror_regular cut.path.vel
    simp_rw [← show ∀ a : Spectrum, mirror (velocity frequency a) =
      velocity frequency (mirror a) from mirror_velocity]
    exact h
  · convert mirror_regular cut.path.lap using 1
    funext t k
    simp only [mirror,opposite_frequency,map_smul]
  · intro k s hs
    have d := conjugateVec.hasFDerivAt.comp_hasDerivAt s (cut.path.eqn (-k) s hs)
    rw [map_sub,map_smul,opposite_frequency] at d
    exact d
  · intro s hs k hk
    have outside : N < frequency (-k) := by rwa [opposite_frequency]
    rw [mirror,cut.support s hs _ outside,map_zero]
  · intro k
    rw [mirror,cut.init,opposite_frequency]
    split
    · have h := inverse_data (x := mass (inverseWeight Z))
        ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
      ext j
      change conj (inverseWeight Z (-k) j) = _
      rw [h.real k j,Complex.conj_conj]
    exact map_zero _
  intro t ht k
  rw [mirror,cut.source t ht,opposite_frequency]
  split
  · rw [mirror_flux _ (cut.path.vel.series t ht)]
    exact congrArg (fun a => flux refDirection a k) (mirror_velocity (z t))
  exact map_zero _

private theorem truncated_div (cut : LogCut N T Z z g) (data : PhysicalData Z)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : Solenoidal (velocity frequency (z t)) := by
  intro k
  rw [velocity, ← innerSL_apply_apply, ContinuousLinearMap.map_smul_of_tower,
    innerSL_apply_apply]
  suffices ⟪refVector k, z t k⟫_ℂ = 0 by rw [this,smul_zero]
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  apply heat_zero_mode (z := fun s => ⟪refVector k, z s k⟫_ℂ) ht.1 (frequency k ^ 2)
    (continuousOn_const.inner ((cut.path.reg.cont k).mono sub))
  · rw [cut.init]
    split
    · exact (inverse_data (x := mass (inverseWeight Z))
        ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩).div k
    exact inner_zero_right _
  intro s hs
  have int : s ∈ Ioo (0:ℝ) T := ⟨hs.1,hs.2.trans_le ht.2⟩
  have mem := Ioo_subset_Icc_self int
  have h := HasDerivAt.inner ℂ (hasDerivAt_const s (refVector k)) (cut.path.eqn k s int)
  have sol : ⟪refVector k, g s k⟫_ℂ = 0 := by
    rw [cut.source s mem k]
    split
    · exact transverse_flux _ (cut.path.vel.series s mem) k
    exact inner_zero_right _
  rw [inner_zero_left, add_zero, inner_sub_right, sol, zero_sub,
    ← innerSL_apply_apply, ContinuousLinearMap.map_smul_of_tower, innerSL_apply_apply] at h
  exact h

theorem LogCut.physical (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : PhysicalData (velocity frequency (z t)) := by
  refine ⟨?_,?_,truncated_div cut data t ht,by simp [velocity,frequency_zero]⟩
  · intro j
    apply summable_of_ne_finset_zero (s := (log_finite N).toFinset)
    intro k hk
    have outside : N < frequency k :=
      lt_of_not_ge (fun h => hk ((log_finite N).mem_toFinset.mpr h))
    simp [velocity,cut.support t ht k outside]
  have eq : z t = mirror (z t) := cut.unique (mirror_cut cut data) hn ht
  have fixed : velocity frequency (z t) = mirror (velocity frequency (z t)) :=
    (congrArg (velocity frequency) eq).trans (mirror_velocity (z t)).symm
  intro k j
  have hm := congrFun fixed (-k)
  rw [mirror,neg_neg] at hm
  exact congrArg (fun v : RefSpace => v j) hm

end PeriodicFlow
