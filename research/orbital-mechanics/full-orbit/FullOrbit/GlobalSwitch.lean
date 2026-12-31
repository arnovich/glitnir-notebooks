import FullOrbit.GlobalData

/-! The terminal angle varies during continuation. Keep it as a fifth
coordinate while changing the other four one at a time. -/

noncomputable section
namespace FullOrbit.Global
open Set Chart

variable {V : Set Observation} {k : Observation → S}

def Lift (k : Observation → S) (y : Observation) : Observation := (k y,y.2)

private lemma inj_lift (h : ∀ L, InjOn (fun z => k (z,L)) {z | (z,L) ∈ V}) :
    InjOn (Lift k) V := by
  rintro ⟨z,t⟩ hz ⟨w,u⟩ hw e
  have ht : t = u := (Prod.mk.inj e).2
  subst u
  exact Prod.ext (h t hz hw (Prod.mk.inj e).1) rfl

private def c₁ : Coordinate Observation :=
  ⟨fun z => z.1.1,fun v => ((v.2,v.1.1.2),v.1.2),by fun_prop,by fun_prop,
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

private def c₂ : Coordinate Observation :=
  ⟨fun z => z.1.2.1,fun v => ((v.1.1.1,v.2,v.1.1.2.2),v.1.2),by fun_prop,by fun_prop,
    fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

private def c₃ : Coordinate Observation :=
  ⟨fun z => z.1.2.2.1,fun v => ((v.1.1.1,v.1.1.2.1,v.2,v.1.1.2.2.2),v.1.2),
    by fun_prop,by fun_prop,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

private def c₄ : Coordinate Observation :=
  ⟨fun z => z.1.2.2.2,fun v => ((v.1.1.1,v.1.1.2.1,v.1.1.2.2.1,v.2),v.1.2),
    by fun_prop,by fun_prop,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem lift_open (o : IsOpen V) (c : ContinuousOn k V)
    (i : ∀ L, PrefixInjective {z | (z,L) ∈ V} (fun z => k (z,L))) :
    IsOpen (Lift k '' V) := by
  have h : OpenImages V id := fun _ _ hv => by simpa using hv
  have j₁ : InjOn (Lift fun z => ((k z).1,z.1.2)) V := inj_lift fun L => (i L).1
  have j₂ : InjOn (Lift fun z => ((k z).1,(k z).2.1,z.1.2.2)) V :=
    inj_lift fun L => (i L).2.1
  have j₃ : InjOn (Lift fun z => ((k z).1,(k z).2.1,(k z).2.2.1,z.1.2.2.2)) V :=
    inj_lift fun L => (i L).2.2.1
  have j₄ : InjOn (Lift k) V := inj_lift fun L => (i L).2.2.2
  have d : ContinuousOn id V := continuousOn_id
  have h₁ := h.replace c₁ (injOn_id V) ((c.fst.prodMk d.fst.snd).prodMk d.snd)
    j₁ (fun _ _ => rfl)
  have h₂ := h₁.replace c₂ j₁ ((c.fst.prodMk (c.snd.fst.prodMk d.fst.snd.snd)).prodMk d.snd)
    j₂ (fun _ _ => rfl)
  have h₃ := h₂.replace c₃ j₂ ((c.fst.prodMk (c.snd.fst.prodMk
    (c.snd.snd.fst.prodMk d.fst.snd.snd.snd))).prodMk d.snd) j₃ (fun _ _ => rfl)
  exact h₃.replace c₄ j₃ (c.prodMk d.snd) j₄ (fun _ _ => rfl) V Subset.rfl o

end FullOrbit.Global
