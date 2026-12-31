import FullOrbit.Equality
import FullOrbit.GlobalData

/-! Locating the angular switches of a physical two-burst wind. -/
noncomputable section
namespace FullOrbit
open Set Real MeasureTheory OrbitLoss Wind

variable {L T F Q s : ℝ} {w : S} {A : Arc L} {z : Choice}

/-- On the five open legs the physical rate is exactly zero or F. -/
structure Schedule (F : ℝ) (w : S) (A : Arc L) : Prop where
  start : 0 ≤ w.1
  first : w.1 ≤ w.2.1
  mid : w.2.1 ≤ w.2.2.1
  second : w.2.2.1 ≤ w.2.2.2
  finish : w.2.2.2 ≤ L
  off₀ : ∀ s ∈ Ioo 0 w.1, rate A s = 0
  on₁ : ∀ s ∈ Ioo w.1 w.2.1, rate A s = F
  off₁ : ∀ s ∈ Ioo w.2.1 w.2.2.1, rate A s = 0
  on₂ : ∀ s ∈ Ioo w.2.2.1 w.2.2.2, rate A s = F
  off₂ : ∀ s ∈ Ioo w.2.2.2 L, rate A s = 0

lemma rate_bounds (h : Capped L F A.t A.q) (hs : s ∈ Ioo 0 L) :
    rate A s ∈ Icc 0 F := by
  have hc := Ioo_subset_Icc_self hs
  have hm : MonotoneOn (fun t => F*A.t t - A.q t) (Icc 0 L) := by
    intro x hx y hy hxy
    dsimp
    linarith [(h.change hx.1 hxy hy.2).2]
  have nn : 0 ≤ deriv A.q s := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    exact A.mono.derivWithin_nonneg
  refine ⟨mul_nonneg (sq_nonneg _) nn,?_⟩
  by_cases hd : DifferentiableAt ℝ A.q s
  · have hh := hm.derivWithin_nonneg (x := s)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
      (((A.dt s hs).const_mul F).fun_sub hd.hasDerivAt).deriv] at hh
    have := A.pos s hc
    rw [← mul_div_assoc,mul_one,sub_nonneg,le_div_iff₀ (by positivity),mul_comm] at hh
    exact hh
  have hf : 0 ≤ F := by
    have he := h.change hs.1.le hs.2.le le_rfl
    exact nonneg_of_mul_nonneg_left (he.1.trans he.2)
      (sub_pos.mpr (A.strict hc (right_mem_Icc.mpr A.ht) hs.2))
  simpa [rate,deriv_zero_of_not_differentiableAt hd] using hf

private lemma leg {i j a b : ℝ} (hi : 0 ≤ i) (hj : j ≤ L)
    (h : ∀ s ∈ Ioo i j, A.q s = a*A.t s + b)
    (s : ℝ) (hs : s ∈ Ioo i j) : rate A s = a := by
  have ht := Ioo_subset_Ioo hi hj hs
  have d := (((A.dt s ht).const_mul a).add_const b).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) h)
  have := A.pos s (Ioo_subset_Icc_self ht)
  rw [rate,d.deriv]
  field_simp

def physical (F Q : ℝ) (z : Choice) : S :=
  (z.1,z.1+z.2.1/F,z.1+(z.2.1+z.2.2)/F,z.1+(Q+z.2.2)/F)

lemma invert (hf : 0 < F) (z : S) : physical F (mass F z) (choice F z) = z := by
  rcases z with ⟨a,b,c,d⟩
  simp only [physical,mass,choice,Prod.mk.injEq,true_and]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

lemma realize (hf : 0 < F) (Q : ℝ) (z : Choice) :
    mass F (physical F Q z) = Q ∧ choice F (physical F Q z) = z := by
  rcases z with ⟨a,b,c⟩
  simp only [physical,mass,choice,Prod.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

structure Ordered (T : ℝ) (w : S) : Prop where
  start : 0 ≤ w.1
  first : w.1 ≤ w.2.1
  mid : w.2.1 ≤ w.2.2.1
  second : w.2.2.1 ≤ w.2.2.2
  finish : w.2.2.2 ≤ T

lemma physical_order (hf : 0 < F) (hz : z ∈ parameters T F Q) :
    Ordered T (physical F Q z) := by
  constructor
  · exact hz.1.1
  · exact le_add_of_nonneg_right (div_nonneg hz.2.1.1 hf.le)
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_right hz.2.2.1) hf.le)
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hz.2.1.2 le_rfl) hf.le)
  change z.1 + (Q+z.2.2)/F ≤ T
  rw [← le_sub_iff_add_le',div_le_iff₀ hf]
  linarith [hz.2.2.2]

lemma schedule_of_times (hf : 0 < F) (hz : z ∈ parameters T F Q)
    (hw : Ordered L w) (hc : cuts A.t w = physical F Q z)
    (h : ∀ s ∈ Icc 0 L, A.q s = pulse F Q z (A.t s)) :
    Schedule F w A := by
  obtain ⟨a,b,c,d,e⟩ := hw
  simp only [cuts,physical,Prod.mk.injEq] at hc
  obtain ⟨ha,hb,hc,hd⟩ := hc
  have i : w.1 ∈ Icc 0 L := ⟨a,b.trans (c.trans (d.trans e))⟩
  have j : w.2.1 ∈ Icc 0 L := ⟨a.trans b,c.trans (d.trans e)⟩
  have k : w.2.2.1 ∈ Icc 0 L := ⟨j.1.trans c,d.trans e⟩
  have l : w.2.2.2 ∈ Icc 0 L := ⟨k.1.trans d,e⟩
  have run (s : ℝ) (hs : s ∈ Icc 0 L) (hs' : w.1 ≤ s) :
      A.q s = bursts F Q z.2 (A.t s-z.1) := by
    have le := A.strict.monotoneOn i hs hs'
    rw [h s hs,pulse,max_eq_left (sub_nonneg.mpr (ha.ge.trans le))]
  have hh := burst_legs hf hz.2.1 hz.2.2.1
  refine ⟨a,b,c,d,e,leg le_rfl i.2 (b := 0) ?_,leg a j.2 (b := -(F*z.1)) ?_,
    leg j.1 k.2 (b := z.2.1) ?_,leg k.1 l.2 (b := -(F*z.1)-z.2.2) ?_,
    leg l.1 le_rfl (b := Q) ?_⟩
  · intro s hs
    have hi : s ∈ Icc 0 L := ⟨hs.1.le,hs.2.le.trans i.2⟩
    rw [h _ hi,HalfOrbit.wait hz ((A.strict hi i hs.2).le.trans ha.le),zero_mul,zero_add]
  · intro s hs
    have hi : s ∈ Icc 0 L := ⟨a.trans hs.1.le,hs.2.le.trans j.2⟩
    have u := A.strict hi j hs.2
    rw [run s hi hs.1.le,(hh _).1 (by linarith)]
    ring
  · intro s hs
    have hi : s ∈ Icc 0 L := ⟨j.1.trans hs.1.le,hs.2.le.trans k.2⟩
    have u := A.strict j hi hs.1
    have v := A.strict hi k hs.2
    rw [run s hi (b.trans hs.1.le),(hh _).2.1 ⟨by linarith,by linarith⟩,zero_mul,zero_add]
  · intro s hs
    have hi : s ∈ Icc 0 L := ⟨k.1.trans hs.1.le,hs.2.le.trans l.2⟩
    have u := A.strict k hi hs.1
    have v := A.strict hi l hs.2
    rw [run s hi (b.trans (c.trans hs.1.le)),(hh _).2.2.1 ⟨by linarith,by linarith⟩]
    ring
  intro s hs
  have hi : s ∈ Icc 0 L := ⟨l.1.trans hs.1.le,hs.2.le⟩
  have u := A.strict l hi hs.1
  rw [run s hi (b.trans (c.trans (d.trans hs.1.le))),(hh _).2.2.2 (by linarith),
    zero_mul,zero_add]

lemma ChartPoint.schedule (h : ChartPoint F w A) (hf : 0 < F) : Schedule F w A :=
  schedule_of_times hf (h.physical.parameters hf)
    ⟨h.start.le,h.first.le,h.gap.le,h.second.le,h.finish.le⟩ (invert hf _).symm h.wind

end FullOrbit
