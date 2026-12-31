import HalfOrbit.SelectWait

/-!
# The boundary where the last pulse reaches the deadline

Choose a single delayed pulse giving the prescribed swept angle. Vary
the initial delay from zero up to that value and split the dose between
the two ends of the remaining window. At the prescribed angle the
second reading is single-valued and varies continuously with the delay.
-/

noncomputable section
namespace HalfOrbit
open Set Real Wind OrbitLoss

variable {T F Q a b c d j : ℝ} {q : ℝ → ℝ} {A B C : Choice → ℝ}

/-- The coordinates are first delay and last pulse amount. -/
def atEnd (T F Q : ℝ) (u : ℝ × ℝ) : Choice := (u.1,Q-u.2,F*(T-u.1)-Q)

lemma Frame.end_mem (h : Frame T F Q) (hd : d ∈ Icc 0 ((F*T-Q)/F)) (hj : j ∈ Icc 0 Q) :
    atEnd T F Q (d,j) ∈ parameters T F Q := by
  have hh := (le_div_iff₀ h.rate).mp hd.2
  have hu : d ≤ T := (mul_le_mul_iff_left₀ h.rate).mp (by linarith [h.loss.1])
  exact ⟨⟨hd.1,hu⟩,⟨sub_nonneg.mpr hj.2,sub_le_self Q hj.1⟩,by change 0 ≤ F*(T-d)-Q; linarith,le_rfl⟩

lemma Grid.single_time (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (n : Reading T F Q q a b c) :
    ∃ D ∈ Icc 0 ((F*T-Q)/F), A (atEnd T F Q (D,0)) = a := by
  let L := (F*T-Q)/F
  have hl : 0 ≤ L := div_nonneg (sub_nonneg.mpr h.capacity) h.rate.le
  have lo := left_mem_Icc.mpr h.loss.1
  have hc : ContinuousOn (fun s => A (atEnd T F Q (s,0))) (Icc 0 L) :=
    g.ca.comp (by unfold atEnd; fun_prop : ContinuousOn (fun s => atEnd T F Q (s,0)) (Icc 0 L))
      (fun _ hs => h.end_mem hs lo)
  have hz := h.end_mem (left_mem_Icc.mpr hl) lo
  have hw := h.end_mem (right_mem_Icc.mpr hl) lo
  have hu : a ≤ A (atEnd T F Q (0,0)) := by
    refine (o.ordered n (g.read _ hz) ?_).1
    intro t ht
    apply n.head h hz _ ht
    · simpa only [atEnd,sub_zero] using (n.mass ht).2
    · intro s hs
      rw [hs.1.antisymm' hs.2,n.1.start]
  have low : A (atEnd T F Q (L,0)) ≤ a := by
    refine (o.ordered (g.read _ hw) n ?_).1
    intro t ht
    refine n.tail h hw rfl ht (min_le_of_right_le ?_)
    have hv := (n.1.change ht.1 ht.2 le_rfl).2
    simp only [id_eq,n.2.1] at hv
    have he : F*L = F*T-Q := mul_div_cancel₀ _ h.rate.ne'
    change F*(t-L) ≤ q t
    linarith
  exact intermediate_value_Icc' hl hc
    (show a ∈ Icc (A (atEnd T F Q (L,0))) (A (atEnd T F Q (0,0))) from ⟨low,hu⟩)

lemma Grid.last_pair (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (n : Reading T F Q q a b c) :
    ∃ z ∈ parameters T F Q, z.2.2 = F*(T-z.1)-Q ∧ A z = a ∧ B z = b := by
  obtain ⟨D,hD,he⟩ := g.single_time h o n
  let f := atEnd T F Q
  have hd := hD.1
  have lo := left_mem_Icc.mpr h.loss.1
  have up := right_mem_Icc.mpr h.loss.1
  have hc : ContinuousOn f (Icc 0 D ×ˢ Icc 0 Q) := by unfold f atEnd; fun_prop
  have hm : MapsTo f (Icc 0 D ×ˢ Icc 0 Q) (parameters T F Q) :=
    fun _ hu => h.end_mem ⟨hu.1.1,hu.1.2.trans hD.2⟩ hu.2
  have top := right_mem_Icc.mpr hd
  have hz := hm (x := (D,0)) ⟨top,lo⟩
  have single : (f (D,0)).2.1 = Q := sub_zero Q
  have bounds (s : ℝ) (hs : s ∈ Icc 0 D) :
      (A ∘ f) (s,Q) ≤ a ∧ a ≤ (A ∘ f) (s,0) := by
    refine ⟨g.low h o n (hm (x := (s,Q)) ⟨hs,up⟩) (sub_self Q) rfl,he.ge.trans ?_⟩
    have hw := hm (x := (s,0)) ⟨hs,lo⟩
    refine (g.order o hz hw ?_).1
    intro t _
    rw [empty_last h hz single,empty_last h hw (sub_zero Q)]
    exact max_le_max le_rfl (min_le_min le_rfl
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 h.rate.le) _))
  have same (s : ℝ) (hs : s ∈ Icc 0 D) (i : ℝ) (hi : i ∈ Icc 0 Q)
      (j : ℝ) (hj : j ∈ Icc 0 Q) (eq : (A ∘ f) (s,i) = (A ∘ f) (s,j)) :
      (B ∘ f) (s,i) = (B ∘ f) (s,j) := by
    have hu := hm (x := (s,i)) ⟨hs,hi⟩
    have hv := hm (x := (s,j)) ⟨hs,hj⟩
    rcases le_total j i with hl|hl
    · exact (g.order o hu hv (fun _ _ => burst_order F Q
        (z := (Q-i,F*(T-s)-Q)) (w := (Q-j,F*(T-s)-Q)) (sub_le_sub_left hl Q) le_rfl _)).2 eq
    exact ((g.order o hv hu (fun _ _ => burst_order F Q
      (z := (Q-j,F*(T-s)-Q)) (w := (Q-i,F*(T-s)-Q)) (sub_le_sub_left hl Q) le_rfl _)).2 eq.symm).symm
  obtain ⟨r,cr,pick,all⟩ := select_speed (V := D) h.loss.1 (g.ca.comp hc hm) (g.cb.comp hc hm)
    bounds same
  have h₀ : r 0 ≤ b := by
    obtain ⟨j,hj,hj',hr⟩ := pick 0 (left_mem_Icc.mpr hd)
    have hu := hm (x := (0,j)) ⟨left_mem_Icc.mpr hd,hj⟩
    refine hr.ge.trans (g.ends h o n hu ?_ rfl hj')
    intro t ht
    rw [ht.1.antisymm' ht.2,n.1.start]
  have h₁ : b ≤ r D := by
    have hv : F*D ∈ Icc 0 (F*T-Q) :=
      ⟨mul_nonneg h.rate.le hd,by linarith [(le_div_iff₀ h.rate).mp hD.2]⟩
    exact (g.single h o n hz hv (empty_last h hz single) he).trans (all D top 0 lo he).le
  obtain ⟨s,hs,hr⟩ := intermediate_value_Icc hd cr (show b ∈ Icc (r 0) (r D) from ⟨h₀,h₁⟩)
  obtain ⟨j,hj,hj',hv⟩ := pick s hs
  exact ⟨f (s,j),hm ⟨hs,hj⟩,rfl,hj',hv.trans hr⟩

end HalfOrbit
