import LongWind.Projection
import Wind.Comparison

/-! The angular form of an orbit uses elapsed time as a dependent
variable. The loss is continuous, with its cap measured against that
elapsed time. -/

noncomputable section
namespace FullOrbit
open Set Real OrbitLoss Wind

/-- An orbit parameterized by unwrapped angle. Here x is inverse radius
and p is the signed radial velocity in physical time. -/
structure Arc (L : ℝ) where
  t : ℝ → ℝ
  x : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  ht : 0 ≤ L
  t0 : t 0 = 0
  x0 : x 0 = 1
  p0 : p 0 = 0
  q0 : q 0 = 0
  ct : ContinuousOn t (Icc 0 L)
  cx : ContinuousOn x (Icc 0 L)
  cp : ContinuousOn p (Icc 0 L)
  cq : ContinuousOn q (Icc 0 L)
  dt : ∀ s ∈ Ioo 0 L, HasDerivAt t (1 / (x s)^2) s
  dx : ∀ s ∈ Ioo 0 L, HasDerivAt x (-p s) s
  dp : ∀ s ∈ Ioo 0 L, HasDerivAt p (x s - 1 + q s) s
  pos : ∀ s ∈ Icc 0 L, 0 < x s
  one : ∀ s ∈ Icc 0 L, x s ≤ 1
  mono : MonotoneOn q (Icc 0 L)
  loss : q L < 1

variable {L T F : ℝ} {θ q r p : ℝ → ℝ} (A : Arc L)

lemma Arc.delay : MonotoneOn (fun s => A.t s - s) (Icc 0 L) := by
  apply rising (g := fun s => 1 / (A.x s)^2 - 1) (A.ct.sub continuousOn_id)
    (fun s hs => (A.dt s hs).sub (hasDerivAt_id' s))
  intro s hs
  have h := Ioo_subset_Icc_self hs
  have hx := A.pos s h
  rw [sub_nonneg,le_div_iff₀ (by positivity)]
  nlinarith [A.one s h]

lemma Arc.strict : StrictMonoOn A.t (Icc 0 L) := by
  intro s hs u hu h
  have hd := A.delay hs hu h.le
  dsimp at hd
  linarith

lemma Arc.duration : L ≤ A.t L := by
  have hd := A.delay (left_mem_Icc.mpr A.ht) (right_mem_Icc.mpr A.ht) A.ht
  simpa [A.t0] using hd

private lemma flat_deriv {f : ℝ → ℝ} {s v w : ℝ} (hs : s ∈ Ioo 0 L)
    (h : ∀ z ∈ Ioo 0 L, f z = w) (hd : HasDerivAt f v s) : v = 0 := by
  have hc : HasDerivAt f 0 s :=
    (hasDerivAt_const s w).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) h)
  exact hd.unique hc

/-- A circular radius throughout the open interval would force first
velocity, then loss, to vanish there. Continuity excludes a final jump. -/
theorem Arc.x_lt_one (hq : 0 < A.q L) : ∃ s ∈ Ioo 0 L, A.x s < 1 := by
  by_contra! h
  have hl := lt_of_le_of_ne A.ht (fun e => hq.ne' ((congrArg A.q e).symm.trans A.q0))
  have ex (s : ℝ) (hs : s ∈ Ioo 0 L) : A.x s = 1 :=
    le_antisymm (A.one s (Ioo_subset_Icc_self hs)) (h s hs)
  have ep (s : ℝ) (hs : s ∈ Ioo 0 L) : A.p s = 0 :=
    neg_eq_zero.mp (flat_deriv hs ex (A.dx s hs))
  have eq (s : ℝ) (hs : s ∈ Ioo 0 L) : A.q s ≤ 0 := by
    have hh := flat_deriv hs ep (A.dp s hs)
    rw [ex s hs] at hh
    linarith
  have hc : L ∈ closure (Ioo 0 L) := by rw [closure_Ioo hl.ne]; exact right_mem_Icc.mpr A.ht
  exact hq.not_ge (ContinuousWithinAt.closure_le hc
    ((A.cq L (right_mem_Icc.mpr A.ht)).mono Ioo_subset_Icc_self) continuousWithinAt_const eq)

theorem Arc.lt_duration (hq : 0 < A.q L) : L < A.t L := by
  obtain ⟨s,hs,hx⟩ := A.x_lt_one hq
  have hp := A.pos s (Ioo_subset_Icc_self hs)
  by_contra! h
  have he (z : ℝ) (hz : z ∈ Ioo 0 L) : A.t z = z := by
    have h₁ := A.delay (left_mem_Icc.mpr A.ht) (Ioo_subset_Icc_self hz) hz.1.le
    have h₂ := A.delay (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr A.ht) hz.2.le
    dsimp at h₁ h₂
    linarith [A.t0]
  have hh : HasDerivAt A.t 1 s := (hasDerivAt_id' s).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) he)
  have hu := (div_eq_iff (pow_ne_zero 2 hp.ne')).mp ((A.dt s hs).unique hh)
  nlinarith

theorem Arc.lt_period (ht : A.t L ≤ 2*π) (hq : 0 < A.q L) : L < 2*π :=
  (A.lt_duration hq).trans_le ht

/-- The clock and state identities on the entire observed interval. -/
structure Matches (A : Arc L) (T : ℝ) (θ q r p : ℝ → ℝ) : Prop where
  finish : A.t L = T
  turn : ∀ s ∈ Icc 0 L, θ (A.t s) = s
  time : ∀ u ∈ Icc 0 T, A.t (θ u) = u
  radial : ∀ s ∈ Icc 0 L, A.x s = (r (A.t s))⁻¹
  velocity : ∀ s ∈ Icc 0 L, A.p s = p (A.t s)
  wind : ∀ s ∈ Icc 0 L, A.q s = q (A.t s)

namespace Matches

variable {A} (h : Matches A T θ q r p)
include h

lemma angle : θ T = L := h.finish ▸ h.turn L (right_mem_Icc.mpr A.ht)

lemma radius : A.x L = (r T)⁻¹ := h.finish ▸ h.radial L (right_mem_Icc.mpr A.ht)

lemma speed : A.p L = p T := h.finish ▸ h.velocity L (right_mem_Icc.mpr A.ht)

lemma total : A.q L = q T := h.finish ▸ h.wind L (right_mem_Icc.mpr A.ht)

end Matches

private structure InverseClock (T : ℝ) (f v g : ℝ → ℝ) : Prop where
  zero : g 0 = 0
  finish : g (f T) = T
  cont : ContinuousOn g (Icc 0 (f T))
  mono : MonotoneOn g (Icc 0 (f T))
  maps : MapsTo g (Icc 0 (f T)) (Icc 0 T)
  inside : MapsTo g (Ioo 0 (f T)) (Ioo 0 T)
  left : ∀ u ∈ Icc 0 T, g (f u) = u
  right : ∀ s ∈ Icc 0 (f T), f (g s) = s
  deriv : ∀ s ∈ Ioo 0 (f T), HasDerivAt g (v (g s))⁻¹ s

/-- The inverse is continuous at both endpoints by compactness, including
the case of a one-point interval. Only interior derivatives are used. -/
private theorem inverse_clock {f v : ℝ → ℝ} (ht : 0 ≤ T) (hz : f 0 = 0)
    (hc : ContinuousOn f (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (v s) s)
    (hv : ∀ s ∈ Ioo 0 T, 0 < v s) : ∃ g, InverseClock T f v g := by
  have hm : StrictMonoOn f (Icc 0 T) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := v) (convex_Icc 0 T) hc
    · rw [interior_Icc]
      exact fun _ hs => (hd _ hs).hasDerivWithinAt
    rwa [interior_Icc]
  have maps : MapsTo f (Icc 0 T) (Icc 0 (f T)) := by
    intro u hu
    exact ⟨hz.ge.trans (hm.monotoneOn (left_mem_Icc.mpr ht) hu hu.1),
      hm.monotoneOn hu (right_mem_Icc.mpr ht) hu.2⟩
  let g := Function.invFunOn f (Icc 0 T)
  have inv (s : ℝ) (hs : s ∈ Icc 0 (f T)) : g s ∈ Icc 0 T ∧ f (g s) = s := by
    apply Function.invFunOn_pos
    exact intermediate_value_Icc ht hc (by rwa [hz])
  have left (u : ℝ) (hu : u ∈ Icc 0 T) : g (f u) = u :=
    hm.injOn (inv _ (maps hu)).1 hu (inv _ (maps hu)).2
  have zero : g 0 = 0 := by simpa [hz] using left _ (left_mem_Icc.mpr ht)
  have mono : StrictMonoOn g (Icc 0 (f T)) := by
    intro s hs u hu h
    apply (hm.lt_iff_lt (inv _ hs).1 (inv _ hu).1).mp
    rwa [(inv _ hs).2,(inv _ hu).2]
  have inside : MapsTo g (Ioo 0 (f T)) (Ioo 0 T) := by
    intro s hs
    obtain ⟨hr,he⟩ := inv s (Ioo_subset_Icc_self hs)
    exact ⟨lt_of_le_of_ne hr.1 (fun e => by rw [← e,hz] at he; exact hs.1.ne he),
      lt_of_le_of_ne hr.2 (fun e => by rw [e] at he; exact hs.2.ne he.symm)⟩
  have cg : ContinuousOn g (Icc 0 (f T)) := by
    let u : Icc 0 T → Icc 0 (f T) := fun s => ⟨f s,maps s.property⟩
    have cu : Continuous u := hc.domRestrict.subtype_mk _
    have su : Function.Surjective u := fun s =>
      ⟨⟨g s,(inv _ s.property).1⟩,Subtype.ext (inv _ s.property).2⟩
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (Topology.IsQuotientMap.of_surjective_continuous su cu).continuous_iff.mpr
    exact continuous_subtype_val.congr fun s => (left s s.property).symm
  refine ⟨g,zero,left _ (right_mem_Icc.mpr ht),cg,mono.monotoneOn,fun _ h => (inv _ h).1,
    inside,left,fun s hs => (inv s hs).2,?_⟩
  intro s hs
  have hn := Icc_mem_nhds hs.1 hs.2
  exact HasDerivAt.of_local_left_inverse ((cg s (Ioo_subset_Icc_self hs)).continuousAt hn)
    (hd _ (inside hs)) (hv _ (inside hs)).ne'
    (Filter.eventually_of_mem hn (fun z hz' => (inv z hz').2))

/-- The angular formulation of a physical wind. The new cap still uses
elapsed time on every subinterval. -/
theorem arc_of_newton (ht : 0 ≤ T) (hf : 0 ≤ F) (d : Capped T F id q) (e : q T < 1)
    (n : Newton T θ q r p) :
    ∃ B : Arc (θ T), Matches B T θ q r p ∧ Capped (θ T) F B.t B.q := by
  obtain ⟨t,h⟩ := inverse_clock ht n.turn.start n.turn.cont n.turn.speed
    (fun s hs => pow_pos (inv_pos.mpr (n.positive s (Ioo_subset_Icc_self hs))) _)
  have w := LongWind.of_cap hf d e.le
  let B : Arc (θ T) := {
    t := t
    x := fun s => (r (t s))⁻¹
    p := p ∘ t
    q := q ∘ t
    ht := (n.turn.range (right_mem_Icc.mpr ht)).1
    t0 := h.zero
    x0 := by simp [h.zero,n.r0]
    p0 := by simp [h.zero,n.p0]
    q0 := by simp [h.zero,d.start]
    ct := h.cont
    cx := (n.cr.comp h.cont h.maps).inv₀ (fun _ hs => (n.positive _ (h.maps hs)).ne')
    cp := n.cp.comp h.cont h.maps
    cq := w.cont.comp h.cont h.maps
    dt := fun s hs => by simpa only [one_div] using h.deriv s hs
    dx := by
      intro s hs
      have hr := n.positive _ (h.maps (Ioo_subset_Icc_self hs))
      convert ((n.dr _ (h.inside hs)).inv hr.ne').comp s (h.deriv s hs) using 1
      · rfl
      simp only [Function.comp_apply]
      field_simp
    dp := by
      intro s hs
      have hr := n.positive _ (h.maps (Ioo_subset_Icc_self hs))
      convert (n.dp _ (h.inside hs)).comp s (h.deriv s hs) using 1
      simp only [Function.comp_apply]
      field_simp
      ring
    pos := fun _ hs => inv_pos.mpr (n.positive _ (h.maps hs))
    one := by
      intro s hs
      have hu := h.maps hs
      exact sub_nonpos.mp (LongWind.strip (n.motion.restrict hu.2) (n.turn.restrict hu.2)
        (w.restrict hu) hu.1).2.1
    mono := w.mono.comp h.mono h.maps
    loss := by simpa only [Function.comp_apply,h.finish] using e
  }
  refine ⟨B,⟨h.finish,h.right,h.left,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,B.q0,?_⟩
  intro s u hs hsu hu
  have hs' : s ∈ Icc 0 (θ T) := ⟨hs,hsu.trans hu⟩
  have hu' : u ∈ Icc 0 (θ T) := ⟨hs.trans hsu,hu⟩
  exact d.change (h.maps hs').1 (h.mono hs' hu' hsu) (h.maps hu').2

/-- Conversely the strictly increasing clock transports the angular
equations and every increment of the loss back to physical time. -/
theorem Arc.newton (d : Capped L F A.t A.q) :
    ∃ θ q r p, Newton (A.t L) θ q r p ∧ Capped (A.t L) F id q ∧
      Matches A (A.t L) θ q r p := by
  obtain ⟨θ,h⟩ := inverse_clock A.ht A.t0 A.ct A.dt
    (fun _ hs => one_div_pos.mpr (pow_pos (A.pos _ (Ioo_subset_Icc_self hs)) _))
  have hd (u : ℝ) (hu : u ∈ Ioo 0 (A.t L)) : HasDerivAt θ ((A.x (θ u))^2) u := by
    simpa using h.deriv u hu
  refine ⟨θ,A.q ∘ θ,fun u => (A.x (θ u))⁻¹,A.p ∘ θ,?_,?_,?_⟩
  · have sweep : Sweep (A.t L) θ (fun u => (A.x (θ u))^2) :=
      ⟨h.zero,h.cont,hd,fun _ _ => sq_nonneg _⟩
    refine ⟨by simpa using sweep,
      (A.cx.comp h.cont h.maps).inv₀ (fun _ hs => (A.pos _ (h.maps hs)).ne'),
      A.cp.comp h.cont h.maps,fun _ hs => inv_pos.mpr (A.pos _ (h.maps hs)),
      by simp [h.zero,A.x0],by simp [h.zero,A.p0],?_,?_⟩
    · intro u hu
      have hx := A.pos _ (h.maps (Ioo_subset_Icc_self hu))
      convert ((A.dx _ (h.inside hu)).inv hx.ne').comp u (hd u hu) using 1
      · rfl
      field_simp
      rfl
    intro u hu
    convert (A.dp _ (h.inside hu)).comp u (hd u hu) using 1
    simp only [Function.comp_apply,div_eq_mul_inv,inv_pow,inv_inv]
    ring
  · refine ⟨by simp [h.zero,A.q0],?_⟩
    intro s u hs hsu hu
    have hs' : s ∈ Icc 0 (A.t L) := ⟨hs,hsu.trans hu⟩
    have hu' : u ∈ Icc 0 (A.t L) := ⟨hs.trans hsu,hu⟩
    simpa only [h.right s hs',h.right u hu',Function.comp_apply,id_eq] using
      d.change (h.maps hs').1 (h.mono hs' hu' hsu) (h.maps hu').2
  refine ⟨rfl,h.left,h.right,?_,?_,?_⟩ <;> intro s hs <;> simp [h.left s hs]

end FullOrbit
