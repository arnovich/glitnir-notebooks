import FullOrbit.GlobalSwitch

/-! The terminal five coordinates of an interior schedule fill an open
neighborhood, provided the four angular prefix maps are injective. -/

noncomputable section
namespace FullOrbit.Global
open Set Real Wind OrbitLoss Chart

variable {F T L : ℝ} {w z : S}

private lemma chart_output (hf : 0 < F) {A : Arc L} (h : ChartPoint F w A) :
    ((A.t L,A.x L,A.p L,A.q L),L) ∈ outputs F := by
  obtain ⟨θ,r,p,n,m⟩ := h.realized
  change DelayedPulses (A.t L) F (A.q L) (A.x L)⁻¹ (A.p L) L
  rw [h.total]
  refine ⟨_,h.physical.parameters hf,θ,r,p,n,?_,m.speed.symm,m.angle⟩
  rw [m.radius,inv_inv]

private lemma family_interior (B : Family F) (pr : PrefixRule F) (h : (z,T) ∈ window F) :
    (B.read (z,T),B.angle z T) ∈ interior (outputs F) := by
  let G := Function.invFunOn B.angles (domain F)
  let H := Function.invFunOn B.stage (window F)
  let lift := fun y : Observation => (G y.1,y.2)
  let U := (B.angles '' domain F) ×ˢ (univ : Set ℝ)
  let W := B.stage '' window F
  let V := U ∩ lift ⁻¹' W
  let k := fun y => B.read (H (lift y))
  have ho : IsOpen W := B.stage_open _ Subset.rfl (window_open F)
  have hu : IsOpen U := (switch_open (domain_open F) B.angles_cont B.angles_inj).prod isOpen_univ
  have cg : ContinuousOn G (B.angles '' domain F) :=
    switch_inverse (domain_open F) B.angles_cont B.angles_inj
  have cl : ContinuousOn lift U :=
    (cg.comp (f := Prod.fst) (s := U) continuousOn_id.fst (fun _ hy => hy.1)).prodMk continuousOn_id.snd
  have hv : IsOpen V := cl.isOpen_inter_preimage hu ho
  have ch : ContinuousOn H W := B.stage_open.inverse (window_open F) B.stage_inj
  have mh : MapsTo H W (window F) := by
    rintro _ ⟨u,hx,rfl⟩
    exact Function.invFunOn_apply_mem hx
  have ck : ContinuousOn k V :=
    (B.read_cont.comp ch mh).comp (cl.mono inter_subset_left) (fun _ hy => hy.2)
  have left (a : S) (ha : a ∈ domain F) : G (B.angles a) = a :=
    B.angles_inj.2.2.2.leftInvOn_invFunOn ha
  have point (a : S) (L : ℝ) (ha : (a,L) ∈ V) :
      ∃ A : Arc L, ChartPoint F a A ∧ k (a,L) = (A.t L,A.x L,A.p L,A.q L) := by
    obtain ⟨u,hu',eu⟩ := ha.1.1
    change B.angles u = a at eu
    subst a
    have hh : (u,L) ∈ W := by
      have hh := ha.2
      change (G (B.angles u),L) ∈ W at hh
      rwa [left _ hu'] at hh
    obtain ⟨⟨b,t⟩,hb,eb⟩ := hh
    have eb' : b = u := (Prod.mk.inj eb).1
    subst b
    have hl : H (u,L) = (u,t) := by
      rw [← eb]
      exact B.stage_inj.leftInvOn_invFunOn hb
    change ∃ A : Arc L, ChartPoint F (B.angles u) A ∧
      B.read (H (G (B.angles u),L)) = (A.t L,A.x L,A.p L,A.q L)
    rw [left _ hu',hl]
    exact B.point hb (Prod.mk.inj eb).2
  have op : IsOpen (Lift k '' V) := lift_open hv ck (fun L => pr (fun w hw => point w L hw))
  have sub : Lift k '' V ⊆ outputs F := by
    rintro _ ⟨⟨a,L⟩,ha,rfl⟩
    obtain ⟨A,hh,eq⟩ := point a L ha
    rw [Lift,eq]
    exact chart_output B.rate hh
  apply interior_maximal sub op
  have ep : lift (B.angles z,B.angle z T) = B.stage (z,T) := Prod.ext (left _ h.1) rfl
  refine ⟨(B.angles z,B.angle z T),⟨⟨mem_image_of_mem _ h.1,mem_univ _⟩,?_⟩,?_⟩
  · change lift _ ∈ W
    rw [ep]
    exact mem_image_of_mem B.stage h
  refine Prod.ext ?_ rfl
  change B.read (H (lift (B.angles z,B.angle z T))) = B.read (z,T)
  rw [ep]
  exact congrArg B.read (B.stage_inj.leftInvOn_invFunOn h)

theorem shot_interior {θ r p : ℝ → ℝ} (hf : 0 < F) (pr : PrefixRule F)
    (ht : T < 2*π) (hz : Interior T F z)
    (n : Newton T θ (pulse F (mass F z) (choice F z)) r p) :
    shot T (mass F z) θ r p ∈ interior (outputs F) := by
  obtain ⟨B⟩ := Chart.family hf
  have h : (z,T) ∈ window F := ⟨hz.longer ht.le,hz.finish,ht⟩
  obtain ⟨a,b,c⟩ := LongWind.unique hz.time.le (hz.law hf) ((B.run z h.1).restrict ht.le) n
  have he := right_mem_Icc.mpr hz.time.le
  simpa only [Family.read,shot,a he,b he,c he] using family_interior B pr h

end FullOrbit.Global
