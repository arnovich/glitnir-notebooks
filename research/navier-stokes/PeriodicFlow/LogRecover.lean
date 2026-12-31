import PeriodicFlow.LogUniform
import PeriodicFlow.TerminalFlow

/-! Recover the spectral solution on a physical slab. First restart against
the bound of a single Fourier evolution. This gives a smooth segment to
which physical uniqueness applies. The common physical bound then allows
one more restart argument, now on the entire requested interval. -/
namespace PeriodicFlow
open Set

variable {Z : Spectrum} {u : ℝ → Spectrum} {S T : ℝ}

private theorem reg_short (h : Regular T u) (le : S ≤ T) : Regular S u := by
  obtain ⟨f,nn,ss,bd⟩ := h.dom
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) le
  exact ⟨fun k => (h.cont k).mono sub,f,nn,ss,fun t ht => bd t (sub ht)⟩

private theorem ev_short (h : Evolution refDirection frequency T u) (le : S ≤ T) :
    Evolution refDirection frequency S u :=
  ⟨reg_short h.reg le,reg_short h.vel le,reg_short h.lap le,
    fun k t ht => h.eqn k t ⟨ht.1,ht.2.trans_le le⟩,reg_short h.velLap le,
    reg_short h.velFlux le⟩

private theorem realize_prefix {a : Spectrum} (ha : Rapid frequency a) (ht : 0 ≤ T)
    (hu : Evolution refDirection frequency T u) (init : u 0 = a) :
    ∃ w, Segment refDirection frequency T w ∧ w 0 = a ∧ EqOn u w (Icc 0 T) := by
  obtain ⟨K,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.vel.total
  have hk (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) : mass (velocity frequency (u t)) ≤ K :=
    (le_abs_self _).trans (bound t mem)
  obtain ⟨w,seg,hw⟩ := finite_restart ha ht (by
    refine ⟨K,(mass_nonneg _).trans (hk _ (right_mem_Icc.mpr ht)),?_⟩
    intro s v hs hv start t mem
    have eq := evolution_unique ref_direction_unit frequency_nonneg hv
      (ev_short hu hs) (start.trans init.symm) t mem
    rw [eq]
    exact hk t ⟨mem.1,mem.2.trans hs⟩)
  exact ⟨w,seg,hw,fun t mem => evolution_unique ref_direction_unit frequency_nonneg hu
    (seg.evolution ref_direction_unit frequency_nonneg ref_length_add)
    (init.trans hw.symm) t mem⟩

variable {v : ℝ → Wind} {p : ℝ → Scalar}

private theorem match_slab (slab : LogSlab (field Z) S v p) (data : PhysicalData Z)
    (ht : 0 < T) (lt : T ≤ S) (seg : Segment refDirection frequency T u)
    (init : u 0 = inverseWeight Z) (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) :
    velocity frequency (u t) = coefficient (v t) := by
  have realized := log_slab data ht seg init
  have eq := slab.unique T ⟨ht.le,lt⟩ _ _
    (realized.solves T (right_mem_Icc.mpr ht.le)) realized.trace mem
  rw [eq,flowField]
  funext k
  exact (extract_mode (seg.smooth.velocities.base.series t mem) k).symm

private theorem recover_bounded (slab : LogSlab (field Z) S v p)
    (data : PhysicalData Z) (ht : 0 < T) (lt : T < S) (K : ℝ) (hk : 0 ≤ K)
    (bound : ∀ t ∈ Icc (0:ℝ) T, mass (coefficient (v t)) ≤ K) :
    ∃ u, Segment refDirection frequency T u ∧ u 0 = inverseWeight Z ∧
      ∀ t ∈ Icc (0:ℝ) T, velocity frequency (u t) = coefficient (v t) := by
  have ha := inverse_data (x := mass (inverseWeight Z))
    ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
  let M := mass (velocity frequency (inverseWeight Z))
  obtain ⟨u,seg,init⟩ := finite_restart ha.rapid ht.le (by
    refine ⟨max K M,hk.trans (le_max_left _ _),?_⟩
    intro s w hs hw start t mem
    rcases (mem.1.trans mem.2).eq_or_lt with zero|pos
    · have eq := le_antisymm (mem.2.trans zero.ge) mem.1
      rw [eq,start]
      exact le_max_right _ _
    obtain ⟨y,seg,init,eq⟩ := realize_prefix ha.rapid pos.le hw start
    rw [eq mem, match_slab slab data pos (hs.trans lt.le) seg init t mem]
    exact (bound t ⟨mem.1,mem.2.trans hs⟩).trans (le_max_left _ _))
  exact ⟨u,seg,init,match_slab slab data ht lt.le seg init⟩

/-- Recover a segment whose velocity coefficients agree with every
physical observation on the prescribed closed prefix. -/
theorem LogSlab.recover (slab : LogSlab (field Z) S v p)
    (data : PhysicalData Z) (ht : 0 < T) (lt : T < S) :
    ∃ u, Segment refDirection frequency T u ∧ u 0 = inverseWeight Z ∧
      ∀ t ∈ Icc (0:ℝ) T, velocity frequency (u t) = coefficient (v t) := by
  obtain ⟨K,hk,bound⟩ := slab.uniform ht lt
  exact recover_bounded slab data ht lt K hk bound

theorem log_recover (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T) :
    ∃ u, Segment refDirection frequency T u ∧ u 0 = inverseWeight Z := by
  obtain ⟨_,lt,_,_,slab⟩ := reg
  obtain ⟨u,seg,init,_⟩ := slab.recover data ht lt
  exact ⟨u,seg,init⟩

end PeriodicFlow
