import Wind.Pulses

/-! Continuity and comparison of the terminal response to two pulses.
The only free parameters are a first allocation and a gap. -/

noncomputable section
namespace Wind
open Set Real OrbitLoss

/-- A and B record the terminal radius and speed throughout the parameter rectangle. -/
def Response (T F Q : ℝ) (A B : ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ rectangle T F Q, ∃ r p, Track T F (bursts F Q z) r p ∧ r T = A z ∧ p T = B z

variable {T F Q a b c : ℝ} {z w : ℝ × ℝ} {A B : ℝ × ℝ → ℝ}
  {q r p R P : ℝ → ℝ}

theorem Window.response (h : Window T F Q) : ∃ A B, Response T F Q A B := by
  choose! r p hz using (fun z hz => h.track (z := z) hz)
  exact ⟨fun z => r z T,fun z => p z T,fun _ hu => ⟨_,_,hz _ hu,rfl,rfl⟩⟩

lemma Response.cont (g : Response T F Q A B) (h : Window T F Q) :
    ContinuousOn A (rectangle T F Q) ∧ ContinuousOn B (rectangle T F Q) := by
  have hc : ContinuousOn (fun z => (A z,B z)) (rectangle T F Q) := by
    apply LipschitzOnWith.continuousOn (K := ⟨64*exp (132*T),by positivity⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    obtain ⟨r,p,n,hr,hp⟩ := g z hz
    obtain ⟨R,P,m,hR,hP⟩ := g w hw
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |A z - A w| |B z - B w| ≤ 64*exp (132*T)*dist z w
    rw [← hr,← hR,← hp,← hP]
    exact n.stability m h.duration dist_nonneg (fun t _ => burst_distance F Q z w t)
  exact ⟨hc.fst,hc.snd⟩

lemma Response.order (g : Response T F Q A B) (h : Window T F Q)
    (hz : z ∈ rectangle T F Q) (hw : w ∈ rectangle T F Q) (ha : z.1 ≤ w.1)
    (hb : w.2 ≤ z.2) : A z ≤ A w ∧ (A z = A w → B z = B w) := by
  obtain ⟨r,p,n,hr,hp⟩ := g z hz
  obtain ⟨R,P,m,hR,hP⟩ := g w hw
  obtain ⟨hl,hu⟩ := m.order n h.duration (fun t _ => burst_order F Q ha hb t)
  rw [← hr,← hR,← hp,← hP]
  exact ⟨hl,fun he => (n.rigid m h.duration h.rate (hu he.ge).symm).1
    (right_mem_Icc.mpr h.duration.1)⟩

lemma Response.same_speed (g : Response T F Q A B) (h : Window T F Q)
    (ha : a ∈ Icc 0 Q) (hb : b ∈ Icc 0 (F*T-Q)) (hc : c ∈ Icc 0 (F*T-Q))
    (hr : A (a,b) = A (a,c)) : B (a,b) = B (a,c) := by
  rcases le_total b c with hl|hl
  · exact ((g.order h (z := (a,c)) (w := (a,b)) ⟨ha,hc⟩ ⟨ha,hb⟩ le_rfl hl).2 hr.symm).symm
  exact (g.order h (z := (a,b)) (w := (a,c)) ⟨ha,hb⟩ ⟨ha,hc⟩ le_rfl hl).2 hr

lemma Response.bounds (g : Response T F Q A B) (h : Window T F Q)
    (n : Track T F q r p) (he : q T = Q) (ha : a ∈ Icc 0 Q) :
    A (0,F*T-Q) ≤ r T ∧ r T ≤ A (a,0) ∧ r T ≤ A (Q,F*T-Q) := by
  have hh := sub_nonneg.mpr h.capacity
  have h₀ := left_mem_Icc.mpr h.loss.1
  have h₁ := right_mem_Icc.mpr h.loss.1
  have h₂ := right_mem_Icc.mpr hh
  have h₃ := left_mem_Icc.mpr hh
  have hl (t : ℝ) (hu : t ∈ Icc 0 T) : bursts F Q (0,F*T-Q) t ≤ q t := by
    have hi := ((n.cap.restrict hu.2).total (unit_sweep t) hu.1).1
    have hj := (n.cap.change hu.1 hu.2 le_rfl).2
    simp only [id_eq,he] at hj
    exact max_le (min_le_of_left_le hi) (min_le_of_right_le (by simp only; linarith))
  have hu (t : ℝ) (hs : t ∈ Icc 0 T) : q t ≤ min Q (F*t) :=
    le_min ((sub_nonneg.mp (n.cap.change hs.1 hs.2 le_rfl).1).trans he.le)
      ((n.cap.restrict hs.2).total (unit_sweep t) hs.1).2
  obtain ⟨_,_,m,hm,_⟩ := g (0,F*T-Q) ⟨h₀,h₂⟩
  obtain ⟨_,_,u,hh',_⟩ := g (a,0) ⟨ha,h₃⟩
  obtain ⟨_,_,v,hv,_⟩ := g (Q,F*T-Q) ⟨h₁,h₂⟩
  rw [← hm,← hh',← hv]
  exact ⟨(n.order m h.duration hl).1,
    (u.order n h.duration (fun t hs => le_max_of_le_right (by simpa using hu t hs))).1,
    (v.order n h.duration (fun t hs => le_max_of_le_left (hu t hs))).1⟩

lemma Response.edge_radius (g : Response T F Q A B) (h : Window T F Q)
    (n : Track T F q r p) (he : q T = Q) :
    ∃ a ∈ Icc 0 Q, A (a,F*T-Q) = r T := by
  have hc : ContinuousOn (fun a => A (a,F*T-Q)) (Icc 0 Q) := (g.cont h).1.comp
    (continuousOn_id.prodMk continuousOn_const)
    (fun _ ha => ⟨ha,right_mem_Icc.mpr (sub_nonneg.mpr h.capacity)⟩)
  obtain ⟨hl,_,hu⟩ := g.bounds h n he (left_mem_Icc.mpr h.loss.1)
  exact intermediate_value_Icc h.loss.1 hc
    (show r T ∈ Icc (A (0,F*T-Q)) (A (Q,F*T-Q)) from ⟨hl,hu⟩)

/-- When the saturated pulses touch the ends, their cumulative loss
dominates the input initially, then lies below it. -/
lemma Response.slower (g : Response T F Q A B) (h : Window T F Q)
    (n : Track T F q r p) (he : q T = Q) (ha : a ∈ Icc 0 Q)
    (hr : A (a,F*T-Q) = r T) : B (a,F*T-Q) ≤ p T := by
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc h.duration.1 (n.cap.continuous h.rate.le)
    (show a ∈ Icc (q 0) (q T) by rwa [n.cap.start,he])
  obtain ⟨_,_,m,hm,hp⟩ := g (a,F*T-Q) ⟨ha,right_mem_Icc.mpr (sub_nonneg.mpr h.capacity)⟩
  rw [← hp]
  apply n.crossing m h.duration h.rate (hm.trans hr).symm hs
  · intro t hu
    exact le_max_of_le_left (le_min ((sub_nonneg.mp (n.cap.change hu.1 hu.2 hs.2).1).trans hs'.le)
      ((n.cap.restrict (hu.2.trans hs.2)).total (unit_sweep t) hu.1).2)
  · intro t hu
    have hj := (n.cap.change (hs.1.trans hu.1) hu.2 le_rfl).2
    simp only [id_eq,he] at hj
    exact max_le (min_le_of_left_le (hs'.ge.trans (sub_nonneg.mp (n.cap.change hs.1 hu.1 hu.2).1)))
      (min_le_of_right_le (by simp only; linarith))

/-- A single pulse has the opposite crossing pattern. Use unused
capacity to locate the switch in order. -/
lemma Response.faster (g : Response T F Q A B) (h : Window T F Q)
    (n : Track T F q r p) (he : q T = Q) (hb : b ∈ Icc 0 (F*T-Q))
    (hr : A (0,b) = r T) : p T ≤ B (0,b) := by
  have d := n.cap.unused (unit_sweep T)
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc h.duration.1 (d.continuous h.rate.le)
    (show b ∈ Icc (F*id 0-q 0) (F*id T-q T) by simpa [n.cap.start,he] using hb)
  obtain ⟨_,_,m,hm,hp⟩ := g (0,b) ⟨left_mem_Icc.mpr h.loss.1,hb⟩
  rw [← hp]
  apply m.crossing n h.duration h.rate (hm.trans hr) hs
  · intro t hu
    have hk := (d.change hu.1 hu.2 hs.2).1
    have hi := ((n.cap.restrict (hu.2.trans hs.2)).total (unit_sweep t) hu.1).1
    simp only [id_eq] at hk hs'
    exact max_le (min_le_of_left_le hi) (min_le_of_right_le (by simp only; linarith))
  · intro t hu
    have hk := (d.change hs.1 hu.1 hu.2).1
    simp only [id_eq] at hk hs'
    exact le_max_of_le_right (le_min ((sub_nonneg.mp (n.cap.change
      (hs.1.trans hu.1) hu.2 le_rfl).1).trans he.le) (by simp only; linarith))

end Wind
