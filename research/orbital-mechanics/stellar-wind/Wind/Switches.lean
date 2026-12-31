import Wind.Comparison
import Wind.Delay

/-!
# Detecting changes in order

Two continuous quantities never decrease. One counts the loss realized
by time t, the other counts the unused capacity Ft−q(t). The two hitting
times below decide all the necessary comparisons, even across plateaus.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

variable {T F Q a b d : ℝ} {q r p : ℝ → ℝ} {z : Choice}

lemma Track.level (n : Track T F q r p) (h : Window T F Q) (he : q T = Q)
    (ha : a ∈ Icc 0 Q) :
    ∃ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, q t ≤ a) ∧ (∀ t ∈ Icc s T, a ≤ q t) := by
  obtain ⟨s,hs,hh⟩ := intermediate_value_Icc h.duration.1 (n.cap.continuous h.rate.le)
    (show a ∈ Icc (q 0) (q T) by rwa [n.cap.start,he])
  exact ⟨s,hs,fun _ ht => (sub_nonneg.mp (n.cap.change ht.1 ht.2 hs.2).1).trans hh.le,
    fun _ ht => hh.ge.trans (sub_nonneg.mp (n.cap.change hs.1 ht.1 ht.2).1)⟩

lemma Track.idle_level (n : Track T F q r p) (h : Window T F Q) (he : q T = Q)
    (hb : b ∈ Icc 0 (F*T-Q)) :
    ∃ u ∈ Icc 0 T, (∀ t ∈ Icc 0 u, F*t-b ≤ q t) ∧ (∀ t ∈ Icc u T, q t ≤ F*t-b) := by
  have l := n.cap.unused (unit_sweep T)
  obtain ⟨u,hu,hh⟩ := intermediate_value_Icc h.duration.1 (l.continuous h.rate.le)
    (show b ∈ Icc (F*id 0-q 0) (F*id T-q T) by simpa [n.cap.start,he] using hb)
  refine ⟨u,hu,?_,?_⟩
  · intro t ht
    have hm := (l.change ht.1 ht.2 hu.2).1
    simp only [id_eq] at hm hh
    linarith
  · intro t ht
    have hm := (l.change hu.1 ht.1 ht.2).1
    simp only [id_eq] at hm hh
    linarith

lemma Track.waiting (n : Track T F q r p) (h : Window T F Q) (he : q T = Q)
    (hz : z ∈ parameters T F Q) (hw : ∀ t ∈ Icc 0 z.1, q t = 0) :
    Alternates T q (pulse F Q z) := by
  obtain ⟨s,hs,hl,hr⟩ := n.level h he hz.2.1
  have hb : F*z.1+z.2.2 ∈ Icc 0 (F*T-Q) :=
    ⟨add_nonneg (mul_nonneg h.rate.le hz.1.1) hz.2.2.1,by linarith [hz.2.2.2]⟩
  obtain ⟨u,hu,hi,hj⟩ := n.idle_level h he hb
  refine ⟨s,hs,u,hu,?_,?_,?_⟩
  · intro t ht
    rw [pulse_pos h.rate hz]
    rcases le_total t z.1 with hd|hd
    · exact le_max_of_le_left (hw t ⟨ht.1,hd⟩).le
    have hv := (n.cap.change hz.1.1 hd (ht.2.trans hs.2)).2
    rw [hw z.1 (right_mem_Icc.mpr hz.1.1),sub_zero] at hv
    exact le_max_of_le_right (le_max_of_le_left (le_min (hl t ht) hv))
  · intro t ht
    have ht' : t ∈ Icc 0 T := ⟨hs.1.trans ht.1,ht.2.trans hu.2⟩
    rw [pulse_pos h.rate hz]
    exact max_le ((n.restrict ht').mass ht'.1).1
      (max_le (min_le_of_left_le (hr t ⟨ht.1,ht'.2⟩))
        (min_le_of_right_le (by linarith [hi t ⟨ht'.1,ht.2⟩])))
  · intro t ht
    have hm := (sub_nonneg.mp (n.cap.change (hu.1.trans ht.1) ht.2 le_rfl).1).trans he.le
    rw [pulse_pos h.rate hz]
    exact le_max_of_le_right (le_max_of_le_right (le_min hm (by linarith [hj t ht])))

lemma Track.last (n : Track T F q r p) (h : Window T F Q) (he : q T = Q)
    (hz : z ∈ parameters T F Q) (hlast : z.2.2 = F*(T-z.1)-Q) :
    Alternates T (pulse F Q z) q := by
  have hb : F*z.1 ∈ Icc 0 (F*T-Q) :=
    ⟨mul_nonneg h.rate.le hz.1.1,by linarith [hz.2.2.1]⟩
  obtain ⟨s,hs,hl,hr⟩ := n.idle_level h he hb
  obtain ⟨u,hu,hi,hj⟩ := n.level h he hz.2.1
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) (hk : min z.2.1 (F*(t-z.1)) ≤ q t) :
      pulse F Q z t ≤ q t := by
    have he' := (n.cap.change ht.1 ht.2 le_rfl).2
    simp only [id_eq,he] at he'
    rw [pulse_pos h.rate hz]
    exact max_le ((n.restrict ht).mass ht.1).1 (max_le hk (min_le_of_right_le (by linarith)))
  refine ⟨s,hs,u,hu,?_,?_,?_⟩
  · intro t ht
    exact bound t ⟨ht.1,ht.2.trans hs.2⟩ (min_le_of_right_le (by linarith [hl t ht]))
  · intro t ht
    rw [pulse_pos h.rate hz]
    exact le_max_of_le_right (le_max_of_le_left (le_min (hi t ⟨hs.1.trans ht.1,ht.2⟩)
      (by linarith [hr t ⟨ht.1,ht.2.trans hu.2⟩])))
  · intro t ht
    exact bound t ⟨hu.1.trans ht.1,ht.2⟩ (min_le_of_left_le (hj t ht))

end Wind
