import HalfOrbit.SelectSigns
import Wind.Selection

/-!
# Matching the first two measurements at a fixed delay

Choose the first allocation with the largest gap, matching minus angle
by an intermediate value. For all smaller first allocations the same
angle can be reached by adjusting the gap. The radius is single-valued
and continuous on that level. Its endpoint values bracket the target.
-/

noncomputable section
namespace HalfOrbit
open Set Real Wind OrbitLoss

variable {T F Q a b c d i j : ℝ} {q : ℝ → ℝ} {z : Choice} {A B C : Choice → ℝ}

lemma Reading.delay_capacity (n : Reading T F Q q a b c)
    (hd : d ∈ Icc 0 T) (hw : ∀ t ∈ Icc 0 d, q t = 0) : 0 ≤ F*(T-d)-Q := by
  have hh := (n.1.change hd.1 hd.2 le_rfl).2
  rw [n.2.1,hw d (right_mem_Icc.mpr hd.1),sub_zero] at hh
  exact sub_nonneg.mpr hh

lemma Grid.low (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (n : Reading T F Q q a b c) (hz : z ∈ parameters T F Q)
    (hi : z.2.1 = 0) (hj : z.2.2 = F*(T-z.1)-Q) : A z ≤ a :=
  (o.ordered (g.read z hz) n (fun _ ht =>
    n.tail h hz hj ht (min_le_of_left_le (hi.trans_le (n.mass ht).1)))).1

lemma Grid.high (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (n : Reading T F Q q a b c) (hz : z ∈ parameters T F Q)
    (hw : ∀ t ∈ Icc 0 z.1, q t = 0) (hj : z.2.2 = 0) : a ≤ A z := by
  refine (o.ordered n (g.read z hz) ?_).1
  intro t ht
  rw [pulse_pos h.rate hz]
  rcases le_total t z.1 with hd|hd
  · exact le_max_of_le_left (hw t ⟨ht.1,hd⟩).le
  have hv := (n.1.change hz.1.1 hd ht.2).2
  rw [hw z.1 (right_mem_Icc.mpr hz.1.1),sub_zero] at hv
  apply le_max_of_le_right
  unfold bursts
  rw [hj,sub_zero]
  exact le_max_of_le_right (le_min (n.mass ht).2 hv)

lemma Grid.edge (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (n : Reading T F Q q a b c) (hd : d ∈ Icc 0 T) (hw : ∀ t ∈ Icc 0 d, q t = 0) :
    ∃ i ∈ Icc 0 Q, A (d,i,F*(T-d)-Q) = a := by
  let H := F*(T-d)-Q
  have hh := right_mem_Icc.mpr (n.delay_capacity hd hw)
  have hc : ContinuousOn (fun i => A (d,i,H)) (Icc 0 Q) :=
    g.ca.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      (fun _ hi => ⟨hd,hi,hh⟩)
  have h₀ : (d,0,H) ∈ parameters T F Q := ⟨hd,left_mem_Icc.mpr h.loss.1,hh⟩
  have h₁ : (d,Q,H) ∈ parameters T F Q := ⟨hd,right_mem_Icc.mpr h.loss.1,hh⟩
  have hl := g.low h o n h₀ rfl rfl
  have hu := (o.ordered n (g.read _ h₁) (fun _ ht => n.head h h₁ hw ht (n.mass ht).2)).1
  exact intermediate_value_Icc h.loss.1 hc
    (show a ∈ Icc (A (d,0,H)) (A (d,Q,H)) from ⟨hl,hu⟩)

lemma Grid.at_delay (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (n : Reading T F Q q a b c) (hd : d ∈ Icc 0 T) (hw : ∀ t ∈ Icc 0 d, q t = 0) :
    ∃ z ∈ parameters T F Q, z.1 = d ∧ A z = a ∧ B z = b := by
  let H := F*(T-d)-Q
  let f := fun z : ℝ × ℝ => (d,z)
  have hh : 0 ≤ H := n.delay_capacity hd hw
  obtain ⟨i,hi,he⟩ := g.edge h o n hd hw
  have hm : MapsTo f (Icc 0 i ×ˢ Icc 0 H) (parameters T F Q) :=
    fun _ hz => ⟨hd,⟨hz.1.1,hz.1.2.trans hi.2⟩,hz.2⟩
  have hc : ContinuousOn f (Icc 0 i ×ˢ Icc 0 H) := continuousOn_const.prodMk continuousOn_id
  have lo := left_mem_Icc.mpr hh
  have up := right_mem_Icc.mpr hh
  have top := right_mem_Icc.mpr hi.1
  have bounds (v : ℝ) (hv : v ∈ Icc 0 i) :
      (A ∘ f) (v,H) ≤ a ∧ a ≤ (A ∘ f) (v,0) := by
    refine ⟨?_,g.high h o n (hm (x := (v,0)) ⟨hv,lo⟩) hw rfl⟩
    exact (g.order o (hm (x := (v,H)) ⟨hv,up⟩) (hm (x := (i,H)) ⟨top,up⟩)
      (fun _ _ => burst_order F Q (z := (v,H)) (w := (i,H)) hv.2 le_rfl _)).1.trans he.le
  have same (v : ℝ) (hv : v ∈ Icc 0 i) (j : ℝ) (hj : j ∈ Icc 0 H)
      (k : ℝ) (hk : k ∈ Icc 0 H) (eq : (A ∘ f) (v,j) = (A ∘ f) (v,k)) :
      (B ∘ f) (v,j) = (B ∘ f) (v,k) := by
    have hz := hm (x := (v,j)) ⟨hv,hj⟩
    have hw' := hm (x := (v,k)) ⟨hv,hk⟩
    rcases le_total k j with ha|ha
    · exact (g.order o hz hw' (fun _ _ =>
        burst_order F Q (z := (v,j)) (w := (v,k)) le_rfl ha _)).2 eq
    exact ((g.order o hw' hz (fun _ _ =>
      burst_order F Q (z := (v,k)) (w := (v,j)) le_rfl ha _)).2 eq.symm).symm
  obtain ⟨r,cr,pick,all⟩ := select_speed (V := i) hh
    (g.ca.comp hc hm) (g.cb.comp hc hm) bounds same
  have h₁ : r i ≤ b := (all i top H up he).ge.trans
    (g.ends h o n (hm (x := (i,H)) ⟨top,up⟩) hw rfl he)
  have h₀ : b ≤ r 0 := by
    obtain ⟨j,hj,hj',hr⟩ := pick 0 (left_mem_Icc.mpr hi.1)
    have hz : (d,0,j) ∈ parameters T F Q := ⟨hd,left_mem_Icc.mpr h.loss.1,hj⟩
    have hu : F*d+j ∈ Icc 0 (F*T-Q) :=
      ⟨add_nonneg (mul_nonneg h.rate.le hd.1) hj.1,by unfold H at hj; linarith [hj.2]⟩
    exact (g.single h o n hz hu (empty_first h hz rfl) hj').trans hr.le
  obtain ⟨v,hv,hr⟩ := intermediate_value_Icc' hi.1 cr (show b ∈ Icc (r i) (r 0) from ⟨h₁,h₀⟩)
  obtain ⟨j,hj,hj',heq⟩ := pick v hv
  exact ⟨f (v,j),hm ⟨hv,hj⟩,rfl,hj',heq.trans hr⟩

end HalfOrbit
