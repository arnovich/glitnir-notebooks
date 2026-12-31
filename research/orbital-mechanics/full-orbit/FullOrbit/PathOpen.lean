import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Local openness by successive changes of one real coordinate.
The intermediate value theorem allows either order on each slice. -/

noncomputable section
namespace FullOrbit
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {U : Set X} {f g : X → X}

/-- The chosen coordinate and the operation of replacing it. -/
structure Coordinate (X : Type*) [TopologicalSpace X] where
  read : X → ℝ
  put : X × ℝ → X
  cr : Continuous read
  cp : Continuous put
  get : ∀ z t, read (put (z,t)) = t
  keep : ∀ z, put (z,read z) = z
  overwrite : ∀ z t s, put (put (z,t),s) = put (z,s)

private lemma bracket {a b t : ℝ} {w : X} {F : X → ℝ → ℝ} {h : X → ℝ}
    (ht : t ∈ Ioo a b) (he : F w t = h w)
    (hi : InjOn (F w) (Icc a b)) (hc : ∀ᶠ z in 𝓝 w, ContinuousOn (F z) (Icc a b))
    (ha : ContinuousAt (fun z => F z a) w) (hb : ContinuousAt (fun z => F z b) w)
    (ch : ContinuousAt h w) :
    ∀ᶠ z in 𝓝 w, ∃ s ∈ Icc a b, F z s = h z := by
  have ab := ht.1.le.trans ht.2.le
  have hw := Ioo_subset_Icc_self ht
  rcases hc.self_of_nhds.strictMonoOn_of_injOn_Icc' ab hi with m|m
  · have l := m (left_mem_Icc.mpr ab) hw ht.1
    have r := m hw (right_mem_Icc.mpr ab) ht.2
    rw [he] at l r
    filter_upwards [hc,ha.tendsto.eventually_lt ch.tendsto l,
      ch.tendsto.eventually_lt hb.tendsto r] with z cz hz hz'
    exact intermediate_value_Icc ab cz ⟨hz.le,hz'.le⟩
  have l := m (left_mem_Icc.mpr ab) hw ht.1
  have r := m hw (right_mem_Icc.mpr ab) ht.2
  rw [he] at l r
  filter_upwards [hc,ch.tendsto.eventually_lt ha.tendsto l,
    hb.tendsto.eventually_lt ch.tendsto r] with z cz hz hz'
  exact intermediate_value_Icc' ab cz ⟨hz'.le,hz.le⟩

/-- A rectangular neighborhood lets the other coordinates vary while
a fixed interval still brackets the desired output. -/
theorem Coordinate.open_image (j : Coordinate X) (o : IsOpen U) (c : ContinuousOn f U)
    (i : InjOn f U) (same : ∀ z ∈ U, j.put (z,j.read (f z)) = f z) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  have eq (z : X) (hz : z ∈ U) (t : ℝ) : j.put (f z,t) = j.put (z,t) := by
    conv_lhs => rw [← same z hz]
    exact j.overwrite _ _ _
  have hx' : j.put (f x,j.read x) = x := (eq x hx _).trans (j.keep _)
  obtain ⟨V,hv,W,hw,sub⟩ := mem_nhds_prod_iff.mp
    ((o.preimage j.cp).mem_nhds (show (f x,j.read x) ∈ j.put ⁻¹' U by
      change j.put (f x,j.read x) ∈ U
      rwa [hx']))
  obtain ⟨a',b',hh,hw'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hw
  obtain ⟨a,ha,ha'⟩ := exists_between hh.1
  obtain ⟨b,hb,hb'⟩ := exists_between hh.2
  have ab := ha'.le.trans hb.le
  have hxv := mem_of_mem_nhds hv
  have inside {z : X} (hz : z ∈ V) {t : ℝ} (ht : t ∈ Icc a b) : j.put (z,t) ∈ U :=
    sub (show (z,t) ∈ V ×ˢ W from ⟨hz,hw' ⟨ha.trans_le ht.1,ht.2.trans_lt hb'⟩⟩)
  let F := fun z t => j.read (f (j.put (z,t)))
  have hi : InjOn (F (f x)) (Icc a b) := by
    intro t ht u hu e
    have h₁ := inside hxv ht
    have h₂ := inside hxv hu
    have h : j.put (f x,t) = j.put (f x,u) := by
      apply i h₁ h₂
      rw [← same _ h₁,← same _ h₂,j.overwrite,j.overwrite]
      exact congrArg (fun r => j.put (f x,r)) e
    simpa only [j.get] using congrArg j.read h
  have hc : ∀ᶠ z in 𝓝 (f x), ContinuousOn (F z) (Icc a b) := by
    filter_upwards [hv] with z hz
    exact j.cr.comp_continuousOn (c.comp
      (j.cp.comp (continuous_const.prodMk continuous_id)).continuousOn (fun _ ht => inside hz ht))
  have hd {t : ℝ} (ht : t ∈ Icc a b) : ContinuousAt (fun z => F z t) (f x) :=
    j.cr.continuousAt.comp ((c.continuousAt (o.mem_nhds (inside hxv ht))).comp
      (f := fun z => j.put (z,t)) (j.cp.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have he : F (f x) (j.read x) = j.read (f x) := by simp [F,hx']
  have hh' := bracket (F := F) (h := j.read) ⟨ha',hb⟩ he hi hc
    (hd (left_mem_Icc.mpr ab)) (hd (right_mem_Icc.mpr ab)) j.cr.continuousAt
  filter_upwards [hv,hh'] with z hz hs
  obtain ⟨t,ht,he'⟩ := hs
  refine ⟨j.put (z,t),inside hz ht,?_⟩
  change j.read (f (j.put (z,t))) = j.read z at he'
  rw [← same _ (inside hz ht),he',j.overwrite,j.keep]

/-- Every open subset of the chosen domain has open image. -/
def OpenImages (U : Set X) (f : X → X) : Prop :=
  ∀ V ⊆ U, IsOpen V → IsOpen (f '' V)

variable [Nonempty X]

theorem OpenImages.inverse (h : OpenImages U f) (o : IsOpen U) (i : InjOn f U) :
    ContinuousOn (Function.invFunOn f U) (f '' U) := by
  refine continuousOn_iff'.mpr fun V hv => ⟨f '' (V ∩ U),h _ inter_subset_right (hv.inter o),?_⟩
  rw [inter_eq_self_of_subset_left (image_mono inter_subset_right),
    i.leftInvOn_invFunOn.image_inter']

theorem OpenImages.replace (h : OpenImages U f) (j : Coordinate X)
    (i : InjOn f U) (c : ContinuousOn g U) (k : InjOn g U)
    (same : ∀ z ∈ U, j.put (f z,j.read (g z)) = g z) : OpenImages U g := by
  intro V sub o
  have v : OpenImages V f := fun W w => h W (w.trans sub)
  have hc := v.inverse o (i.mono sub)
  let r := Function.invFunOn f V
  have hr : MapsTo r (f '' V) U := by
    rintro _ ⟨z,hz,rfl⟩
    exact sub (Function.invFunOn_apply_mem hz)
  have hh : InjOn (g ∘ r) (f '' V) := k.comp (Function.invFunOn_injOn_image f V) hr
  have he (y : X) (hy : y ∈ f '' V) : j.put (y,j.read ((g ∘ r) y)) = (g ∘ r) y := by
    obtain ⟨z,hz,rfl⟩ := hy
    simpa only [Function.comp_apply,r,(i.mono sub).leftInvOn_invFunOn hz] using same z (sub hz)
  have ho := j.open_image (h V sub o) (c.comp hc hr) hh he
  rwa [image_comp,(i.mono sub).invFunOn_image Subset.rfl] at ho

/-- Four ordered coordinates, used both for switches and for observations. -/
abbrev S := ℝ × ℝ × ℝ × ℝ

/-- Successively replacing inputs by the corresponding outputs preserves
injectivity at each step. -/
def PrefixInjective (U : Set S) (f : S → S) : Prop :=
  InjOn (fun z => ((f z).1,z.2)) U ∧
  InjOn (fun z => ((f z).1,(f z).2.1,z.2.2)) U ∧
  InjOn (fun z => ((f z).1,(f z).2.1,(f z).2.2.1,z.2.2.2)) U ∧ InjOn f U

private def first : Coordinate S :=
  ⟨fun z => z.1,fun v => (v.2,v.1.2),by fun_prop,by fun_prop,
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

private def second : Coordinate S :=
  ⟨fun z => z.2.1,fun v => (v.1.1,v.2,v.1.2.2),by fun_prop,by fun_prop,
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

private def third : Coordinate S :=
  ⟨fun z => z.2.2.1,fun v => (v.1.1,v.1.2.1,v.2,v.1.2.2.2),by fun_prop,by fun_prop,
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

private def fourth : Coordinate S :=
  ⟨fun z => z.2.2.2,fun v => (v.1.1,v.1.2.1,v.1.2.2.1,v.2),by fun_prop,by fun_prop,
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

variable {V : Set S} {k : S → S}

theorem PrefixInjective.openImages (i : PrefixInjective V k) (c : ContinuousOn k V) :
    OpenImages V k := by
  have h : OpenImages V id := fun _ _ o => by simpa using o
  have h₁ := h.replace first (injOn_id V) (c.fst.prodMk continuousOn_id.snd) i.1 (fun _ _ => rfl)
  have h₂ := h₁.replace second i.1
    (c.fst.prodMk (c.snd.fst.prodMk continuousOn_id.snd.snd)) i.2.1 (fun _ _ => rfl)
  have h₃ := h₂.replace third i.2.1
    (c.fst.prodMk (c.snd.fst.prodMk (c.snd.snd.fst.prodMk continuousOn_id.snd.snd.snd)))
    i.2.2.1 (fun _ _ => rfl)
  exact h₃.replace fourth i.2.2.1 c i.2.2.2 (fun _ _ => rfl)

theorem switch_open (o : IsOpen V) (c : ContinuousOn k V) (i : PrefixInjective V k) :
    IsOpen (k '' V) := i.openImages c V Subset.rfl o

theorem switch_inverse (o : IsOpen V) (c : ContinuousOn k V) (i : PrefixInjective V k) :
    ContinuousOn (Function.invFunOn k V) (k '' V) :=
  (i.openImages c).inverse o i.2.2.2

end FullOrbit
