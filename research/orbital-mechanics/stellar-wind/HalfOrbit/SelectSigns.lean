import HalfOrbit.SelectGrid

/-!
# Signs of the cumulative loss difference

Compare a candidate pair against an arbitrary history. The complementary
amount F t - q t is nondecreasing, just as q t is. Hitting a level of
either function locates a change of order, even when it has a plateau.
-/

noncomputable section
namespace HalfOrbit
open Set Real Wind OrbitLoss

variable {T F Q a b c i j t : ℝ} {q : ℝ → ℝ} {z : Choice}

lemma Reading.mass (n : Reading T F Q q a b c) (ht : t ∈ Icc 0 T) : q t ∈ Icc 0 Q :=
  ⟨((n.1.restrict ht.2).total (unit_sweep t) ht.1).1,
    (sub_nonneg.mp (n.1.change ht.1 ht.2 le_rfl).1).trans n.2.1.le⟩

lemma Reading.level (n : Reading T F Q q a b c) (h : Frame T F Q) (hi : i ∈ Icc 0 Q) :
    ∃ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, q t ≤ i) ∧ (∀ t ∈ Icc s T, i ≤ q t) := by
  obtain ⟨s,hs,hh⟩ := intermediate_value_Icc h.duration.1 (n.1.continuous h.rate.le)
    (show i ∈ Icc (q 0) (q T) by rwa [n.1.start,n.2.1])
  exact ⟨s,hs,fun _ ht => (sub_nonneg.mp (n.1.change ht.1 ht.2 hs.2).1).trans hh.le,
    fun _ ht => hh.ge.trans (sub_nonneg.mp (n.1.change hs.1 ht.1 ht.2).1)⟩

lemma Reading.idle (n : Reading T F Q q a b c) (h : Frame T F Q) (hj : j ∈ Icc 0 (F*T-Q)) :
    ∃ u ∈ Icc 0 T, (∀ t ∈ Icc 0 u, F*t-j ≤ q t) ∧ (∀ t ∈ Icc u T, q t ≤ F*t-j) := by
  have l := n.1.unused (unit_sweep T)
  obtain ⟨u,hu,hh⟩ := intermediate_value_Icc h.duration.1 (l.continuous h.rate.le)
    (show j ∈ Icc (F*id 0-q 0) (F*id T-q T) by simpa [n.1.start,n.2.1] using hj)
  refine ⟨u,hu,?_,?_⟩
  · intro t ht
    have hm := (l.change ht.1 ht.2 hu.2).1
    simp only [id_eq] at hm hh
    linarith
  · intro t ht
    have hm := (l.change hu.1 ht.1 ht.2).1
    simp only [id_eq] at hm hh
    linarith

lemma Reading.head (n : Reading T F Q q a b c) (h : Frame T F Q)
    (hz : z ∈ parameters T F Q) (hw : ∀ t ∈ Icc 0 z.1, q t = 0)
    (ht : t ∈ Icc 0 T) (hi : q t ≤ z.2.1) : q t ≤ pulse F Q z t := by
  rw [pulse_pos h.rate hz]
  rcases le_total t z.1 with hd|hd
  · exact le_max_of_le_left (hw t ⟨ht.1,hd⟩).le
  have hv := (n.1.change hz.1.1 hd ht.2).2
  rw [hw z.1 (right_mem_Icc.mpr hz.1.1),sub_zero] at hv
  exact le_max_of_le_right (le_max_of_le_left (le_min hi hv))

lemma Reading.tail (n : Reading T F Q q a b c) (h : Frame T F Q)
    (hz : z ∈ parameters T F Q) (hlast : z.2.2 = F*(T-z.1)-Q) (ht : t ∈ Icc 0 T)
    (hk : min z.2.1 (F*(t-z.1)) ≤ q t) : pulse F Q z t ≤ q t := by
  have he := (n.1.change ht.1 ht.2 le_rfl).2
  simp only [id_eq,n.2.1] at he
  rw [pulse_pos h.rate hz]
  exact max_le (n.mass ht).1 (max_le hk (min_le_of_right_le (by linarith)))

lemma Reading.early (n : Reading T F Q q a b c) (h : Frame T F Q)
    (hz : z ∈ parameters T F Q) (hw : ∀ t ∈ Icc 0 z.1, q t = 0) :
    Alternates T q (pulse F Q z) := by
  obtain ⟨s,hs,hl,hr⟩ := n.level h hz.2.1
  have hb : F*z.1+z.2.2 ∈ Icc 0 (F*T-Q) :=
    ⟨add_nonneg (mul_nonneg h.rate.le hz.1.1) hz.2.2.1,by linarith [hz.2.2.2]⟩
  obtain ⟨u,hu,hi,hj⟩ := n.idle h hb
  refine ⟨s,hs,u,hu,?_,?_,?_⟩
  · exact fun t ht => n.head h hz hw ⟨ht.1,ht.2.trans hs.2⟩ (hl t ht)
  · intro t ht
    have ht' : t ∈ Icc 0 T := ⟨hs.1.trans ht.1,ht.2.trans hu.2⟩
    rw [pulse_pos h.rate hz]
    exact max_le (n.mass ht').1
      (max_le (min_le_of_left_le (hr t ⟨ht.1,ht'.2⟩))
        (min_le_of_right_le (by linarith [hi t ⟨ht'.1,ht.2⟩])))
  · intro t ht
    rw [pulse_pos h.rate hz]
    exact le_max_of_le_right (le_max_of_le_right
      (le_min (n.mass ⟨hu.1.trans ht.1,ht.2⟩).2 (by linarith [hj t ht])))

lemma Reading.late (n : Reading T F Q q a b c) (h : Frame T F Q)
    (hz : z ∈ parameters T F Q) (hlast : z.2.2 = F*(T-z.1)-Q) :
    Alternates T (pulse F Q z) q := by
  have hb : F*z.1 ∈ Icc 0 (F*T-Q) :=
    ⟨mul_nonneg h.rate.le hz.1.1,by linarith [hz.2.2.1]⟩
  obtain ⟨s,hs,hl,hr⟩ := n.idle h hb
  obtain ⟨u,hu,hi,hj⟩ := n.level h hz.2.1
  refine ⟨s,hs,u,hu,?_,?_,?_⟩
  · intro t ht
    exact n.tail h hz hlast ⟨ht.1,ht.2.trans hs.2⟩ (min_le_of_right_le (by linarith [hl t ht]))
  · intro t ht
    rw [pulse_pos h.rate hz]
    exact le_max_of_le_right (le_max_of_le_left (le_min (hi t ⟨hs.1.trans ht.1,ht.2⟩)
      (by linarith [hr t ⟨ht.1,ht.2.trans hu.2⟩])))
  · intro t ht
    exact n.tail h hz hlast ⟨hu.1.trans ht.1,ht.2⟩ (min_le_of_left_le (hj t ht))

variable {A B C : Choice → ℝ}

/-- A pulse at each end of the available window minimizes the second
reading among histories with the same first reading and delay restriction. -/
lemma Grid.ends (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (n : Reading T F Q q a b c) (hz : z ∈ parameters T F Q)
    (hw : ∀ t ∈ Icc 0 z.1, q t = 0) (hlast : z.2.2 = F*(T-z.1)-Q)
    (he : A z = a) : B z ≤ b := by
  obtain ⟨s,hs,hl,hr⟩ := n.level h hz.2.1
  exact (o.crossed n (g.read z hz) he.symm hs
    (fun t ht => n.head h hz hw ⟨ht.1,ht.2.trans hs.2⟩ (hl t ht))
    (fun t ht => n.tail h hz hlast ⟨hs.1.trans ht.1,ht.2⟩ (min_le_of_left_le (hr t ht)))).1

/-- A single full-rate pulse gives the upper bound instead. -/
lemma Grid.single (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (n : Reading T F Q q a b c) (hz : z ∈ parameters T F Q)
    (hj : j ∈ Icc 0 (F*T-Q))
    (hf : ∀ t, pulse F Q z t = max 0 (min Q (F*t-j))) (he : A z = a) : b ≤ B z := by
  obtain ⟨s,hs,hl,hr⟩ := n.idle h hj
  refine (o.crossed (g.read z hz) n he hs ?_ ?_).1
  · intro t ht
    rw [hf]
    exact max_le (n.mass ⟨ht.1,ht.2.trans hs.2⟩).1 (min_le_of_right_le (hl t ht))
  · intro t ht
    rw [hf]
    exact le_max_of_le_right (le_min (n.mass ⟨hs.1.trans ht.1,ht.2⟩).2 (hr t ht))

lemma empty_first (h : Frame T F Q) (hz : z ∈ parameters T F Q) (he : z.2.1 = 0)
    (t : ℝ) : pulse F Q z t = max 0 (min Q (F*t-(F*z.1+z.2.2))) := by
  rw [pulse_pos h.rate hz,bursts,he,← max_assoc,max_eq_left (min_le_left _ _),
    show F*(t-z.1)-z.2.2 = F*t-(F*z.1+z.2.2) by ring]

lemma empty_last (h : Frame T F Q) (hz : z ∈ parameters T F Q) (he : z.2.1 = Q)
    (t : ℝ) : pulse F Q z t = max 0 (min Q (F*t-F*z.1)) := by
  rw [pulse_pos h.rate hz,bursts,he,
    max_eq_left (min_le_min le_rfl (sub_le_self (F*(t-z.1)) hz.2.2.1)),mul_sub]

end HalfOrbit
