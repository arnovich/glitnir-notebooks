import FullOrbit.PathPrefix

/-! Local coordinates for four interior switches. At a fixed terminal
angle the terminal time is free to vary inside the physical window. -/

noncomputable section
namespace FullOrbit
open Set Real OrbitLoss Wind

variable {F L T : ℝ} {w z : S}

/-- Every point of the chart comes with both an angular orbit and an
actual physical pulse schedule. -/
structure ChartPoint (F : ℝ) (w : S) (A : Arc L) : Prop where
  bound : A.t L < 2*π
  cap : Capped L F A.t A.q
  start : 0 < w.1
  first : w.1 < w.2.1
  gap : w.2.1 < w.2.2.1
  second : w.2.2.1 < w.2.2.2
  finish : w.2.2.2 < L
  physical : Interior (A.t L) F (cuts A.t w)
  total : A.q L = mass F (cuts A.t w)
  realized : ∃ θ r p, Newton (A.t L) θ
    (pulse F (mass F (cuts A.t w)) (choice F (cuts A.t w))) r p ∧
    Matches A (A.t L) θ (pulse F (mass F (cuts A.t w)) (choice F (cuts A.t w))) r p

lemma ChartPoint.wind {A : Arc L} (h : ChartPoint F w A) (s : ℝ) (hs : s ∈ Icc 0 L) :
    A.q s = pulse F (mass F (cuts A.t w)) (choice F (cuts A.t w)) (A.t s) := by
  obtain ⟨_,_,_,_,e⟩ := h.realized
  exact e.wind s hs

namespace Chart

abbrev Observation := S × ℝ

def window (F : ℝ) : Set Observation :=
  {u | u.1 ∈ domain F ∧ u.1.2.2.2 < u.2 ∧ u.2 < 2*π}

theorem window_open (F : ℝ) : IsOpen (window F) :=
  ((domain_open F).preimage continuous_fst).inter
    ((isOpen_lt (by fun_prop : Continuous (fun u : Observation => u.1.2.2.2)) continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

lemma window_time {u : Observation} (h : u ∈ window F) : u.2 ∈ Icc 0 (2*π) :=
  ⟨(Interior.d h.1).1.trans h.2.1.le,h.2.2.le⟩

private def last : Coordinate Observation :=
  ⟨Prod.snd,fun u => (u.1.1,u.2),continuous_snd,by fun_prop,fun _ _ => rfl,
    fun _ => rfl,fun _ _ _ => rfl⟩

variable (B : Family F)

def Family.stage (u : Observation) : Observation := (u.1,B.angle u.1 u.2)

lemma Family.stage_inj : InjOn B.stage (window F) := by
  rintro ⟨z,t⟩ hz ⟨w,u⟩ hw e
  have ez : z = w := congrArg Prod.fst e
  subst w
  exact Prod.ext rfl ((B.strict hz.1).injOn (window_time hz) (window_time hw) (congrArg Prod.snd e))

lemma Family.stage_open : OpenImages (window F) B.stage := by
  intro V sub o
  have h : V ⊆ domain F ×ˢ Icc 0 (2*π) := fun _ hv => ⟨(sub hv).1,window_time (sub hv)⟩
  exact last.open_image o (continuousOn_id.fst.prodMk (B.cont.fst.mono h))
    (B.stage_inj.mono sub) (fun _ _ => rfl)

def Family.read (u : Observation) : S :=
  (u.2,(B.radius u.1 u.2)⁻¹,B.speed u.1 u.2,mass F u.1)

lemma Family.read_cont : ContinuousOn B.read (window F) := by
  have h : window F ⊆ domain F ×ˢ Icc 0 (2*π) := fun _ hu => ⟨hu.1,window_time hu⟩
  have hc := (B.cont.mono h).snd
  have hm : Continuous (fun u : Observation => mass F u.1) := by unfold mass; fun_prop
  exact continuousOn_id.snd.prodMk
    ((hc.fst.inv₀ (fun _ hu => ((B.run _ hu.1).positive _ (window_time hu)).ne')).prodMk
      (hc.snd.prodMk hm.continuousOn))

lemma Family.point (h : (z,T) ∈ window F) (e : B.angle z T = L) :
    ∃ A : Arc L, ChartPoint F (B.angles z) A ∧ B.read (z,T) = (A.t L,A.x L,A.p L,A.q L) := by
  subst L
  have hz : Interior T F z := { (show Interior (2*π) F z from h.1) with finish := h.2.1 }
  have n := (B.run z h.1).restrict (show T ≤ 2*π from h.2.2.le)
  obtain ⟨A,m,d⟩ := arc_of_newton hz.time.le B.rate.le (hz.cap B.rate)
    ((hz.total B.rate).trans_lt hz.loss) n
  have eq : cuts A.t (B.angles z) = z := by
    simp only [angles,cuts,m.time _ hz.a,m.time _ hz.b,m.time _ hz.c,m.time _ hz.d]
  have ht := window_time h
  have s := (B.strict h.1).mono (Icc_subset_Icc_right ht.2)
  have he := m.total.trans (hz.total B.rate)
  refine ⟨A,⟨m.finish.trans_lt h.2.2,d,?_,s hz.a hz.b hz.first,s hz.b hz.c hz.gap,
    s hz.c hz.d hz.second,s hz.d (right_mem_Icc.mpr hz.time.le) hz.finish,?_,?_,?_⟩,?_⟩
  · exact n.turn.start ▸ s (left_mem_Icc.mpr hz.time.le) hz.a hz.start
  · rw [m.finish,eq]
    exact hz
  · rw [eq]
    exact he
  · rw [m.finish,eq]
    exact ⟨_,_,_,n,m⟩
  rw [m.finish,m.radius,m.speed,he]
  rfl

/-- Hold L fixed in the open image of the variable-time observation
map. Then replace the physical cuts by their angular coordinates. -/
theorem Family.slice (h : (z,T) ∈ window F) (e : B.angle z T = L) :
    ∃ (V : Set S) (O : S → S), IsOpen V ∧ B.angles z ∈ V ∧ ContinuousOn O V ∧
      O (B.angles z) = B.read (z,T) ∧
      ∀ w ∈ V, ∃ A : Arc L, ChartPoint F w A ∧ O w = (A.t L,A.x L,A.p L,A.q L) := by
  let stageInv := Function.invFunOn B.stage (window F)
  let W := (fun u : S => (u,L)) ⁻¹' (B.stage '' window F)
  have hw : IsOpen W := (B.stage_open _ Subset.rfl (window_open F)).preimage
    (continuous_id.prodMk continuous_const)
  have sub : W ⊆ domain F := by
    rintro u ⟨⟨y,t⟩,hy,eq⟩
    have hu : y = u := (Prod.mk.inj eq).1
    exact hu ▸ hy.1
  have hm : z ∈ W := ⟨(z,T),h,Prod.ext rfl e⟩
  have ci : ContinuousOn stageInv (B.stage '' window F) :=
    B.stage_open.inverse (window_open F) B.stage_inj
  have sel : MapsTo (fun u : S => stageInv (u,L)) W (window F) := by
    intro u hu
    exact Function.invFunOn_image_image_subset _ _ (mem_image_of_mem _ hu)
  have cs : ContinuousOn (fun u : S => B.read (stageInv (u,L))) W :=
    B.read_cont.comp (ci.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => hu)) sel
  let angInv := Function.invFunOn B.angles (domain F)
  let V := B.angles '' W
  let O := fun w => B.read (stageInv (angInv w,L))
  have cv : ContinuousOn angInv V :=
    (switch_inverse (domain_open F) B.angles_cont B.angles_inj).mono (image_mono sub)
  have left (y : S) (hy : y ∈ W) : angInv (B.angles y) = y :=
    B.angles_inj.2.2.2.leftInvOn_invFunOn (sub hy)
  have sv : MapsTo angInv V W := by
    rintro _ ⟨y,hy,rfl⟩
    rwa [left _ hy]
  refine ⟨V,O,B.angles_inj.openImages B.angles_cont W sub hw,mem_image_of_mem _ hm,
    cs.comp cv sv,?_,?_⟩
  · unfold O
    rw [left z hm,← e]
    exact congrArg B.read (B.stage_inj.leftInvOn_invFunOn h)
  rintro _ ⟨y,hy,rfl⟩
  unfold O
  rw [left _ hy]
  obtain ⟨⟨u,t⟩,hu,eq⟩ := hy
  have eu : u = y := (Prod.mk.inj eq).1
  subst u
  have et : B.angle y t = L := (Prod.mk.inj eq).2
  have hh : stageInv (y,L) = (y,t) := by
    rw [← et]
    exact B.stage_inj.leftInvOn_invFunOn hu
  rw [hh]
  exact B.point hu et

end Chart

/-- At fixed terminal angle every nearby quadruple of angular switches
has a physical realization, with continuous terminal readings. -/
theorem angular_chart {θ r p : ℝ → ℝ} (hf : 0 < F)
    (ht : T < 2*π) (hz : Interior T F z)
    (n : Newton T θ (pulse F (mass F z) (choice F z)) r p) :
    ∃ (V : Set S) (O : S → S), IsOpen V ∧ cuts θ z ∈ V ∧ ContinuousOn O V ∧
      O (cuts θ z) = (T,(r T)⁻¹,p T,mass F z) ∧
      ∀ w ∈ V, ∃ A : Arc (θ T), ChartPoint F w A ∧ O w = (A.t (θ T),A.x (θ T),A.p (θ T),A.q (θ T)) := by
  obtain ⟨B⟩ := Chart.family hf
  have h : (z,T) ∈ Chart.window F := ⟨hz.longer ht.le,hz.finish,ht⟩
  obtain ⟨a,b,c⟩ := LongWind.unique hz.time.le (hz.law hf) ((B.run z h.1).restrict ht.le) n
  have he := right_mem_Icc.mpr hz.time.le
  have eq : cuts θ z = B.angles z := by
    simp only [Chart.Family.angles,cuts,a hz.a,a hz.b,a hz.c,a hz.d]
  rw [eq]
  obtain ⟨V,O,hv,hm,co,ho,all⟩ := B.slice h (a he)
  refine ⟨V,O,hv,hm,co,?_,all⟩
  rw [ho]
  simp only [Chart.Family.read,b he,c he]

end FullOrbit
