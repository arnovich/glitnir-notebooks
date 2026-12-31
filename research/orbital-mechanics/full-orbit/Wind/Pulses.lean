import Wind.Crossing

/-!
# A two-pulse family written in physical time

The first pulse loses a. The intervening gap leaves b of rate capacity
unused. Each pulse uses the full rate F. The second pulse ends once
cumulative loss reaches Q. Either pulse or either coast can be empty.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

/-- Parameters are first loss and unused capacity between pulses. -/
def rectangle (T F Q : ℝ) : Set (ℝ × ℝ) := Icc 0 Q ×ˢ Icc 0 (F*T-Q)

def bursts (F Q : ℝ) (z : ℝ × ℝ) (t : ℝ) :=
  max (min z.1 (F*t)) (min Q (F*t-z.2))

def TwoPulses (T F Q R P : ℝ) :=
  ∃ z ∈ rectangle T F Q, ∃ θ r p, Newton T θ (bursts F Q z) r p ∧ r T = R ∧ p T = P

variable {T F Q a b t : ℝ} {z w : ℝ × ℝ}

/-- The four successive legs have slopes F, 0, F and 0. -/
theorem burst_legs (hf : 0 < F) (ha : a ∈ Icc 0 Q) (hb : 0 ≤ b) (t : ℝ) :
    (t ≤ a/F → bursts F Q (a,b) t = F*t) ∧
    (t ∈ Icc (a/F) ((a+b)/F) → bursts F Q (a,b) t = a) ∧
    (t ∈ Icc ((a+b)/F) ((Q+b)/F) → bursts F Q (a,b) t = F*t-b) ∧
    ((Q+b)/F ≤ t → bursts F Q (a,b) t = Q) := by
  simp only [bursts,mem_Icc,div_le_iff₀ hf,le_div_iff₀ hf]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    rw [min_eq_right (by linarith : F*t ≤ a)]
    exact max_eq_left (min_le_of_right_le (by linarith))
  · rintro ⟨h₁,h₂⟩
    rw [min_eq_left (by linarith : a ≤ F*t)]
    exact max_eq_left (min_le_of_right_le (by linarith))
  · rintro ⟨h₁,h₂⟩
    rw [min_eq_right (by linarith : F*t-b ≤ Q)]
    exact max_eq_right (min_le_of_left_le (by linarith))
  · intro h
    rw [min_eq_left (by linarith : Q ≤ F*t-b)]
    exact max_eq_right (min_le_of_left_le ha.2)

lemma Window.cap (h : Window T F Q) (hz : z ∈ rectangle T F Q) :
    Capped T F id (bursts F Q z) := by
  refine ⟨?_,?_⟩
  · rw [bursts,mul_zero,min_eq_right hz.1.1]
    exact max_eq_left (min_le_of_right_le (sub_nonpos.mpr hz.2.1))
  intro s t _ hst _
  have hx := mul_nonneg h.rate.le (sub_nonneg.mpr hst)
  have hy := mul_le_mul_of_nonneg_left hst h.rate.le
  constructor
  · exact sub_nonneg.mpr (max_le_max (min_le_min le_rfl hy)
      (min_le_min le_rfl (sub_le_sub_right hy _)))
  rw [sub_le_iff_le_add,add_comm (F * _),id_eq,id_eq,bursts,bursts,← max_add_add_right,
    ← min_add_add_right,← min_add_add_right]
  exact max_le_max (min_le_min (le_add_of_nonneg_right hx) (by linarith))
    (min_le_min (le_add_of_nonneg_right hx) (by linarith))

lemma Window.finish (_h : Window T F Q) (hz : z ∈ rectangle T F Q) : bursts F Q z T = Q := by
  rw [bursts,min_eq_left (show Q ≤ F*T-z.2 by linarith [hz.2.2])]
  exact max_eq_right (min_le_of_left_le hz.1.2)

lemma Window.track (h : Window T F Q) (hz : z ∈ rectangle T F Q) :
    ∃ r p, Track T F (bursts F Q z) r p := by
  have he := (h.finish hz).trans_lt h.loss.2
  obtain ⟨θ,r,p,n⟩ := time_solution h.duration h.rate.le (h.cap hz) he
  exact ⟨r,p,h.cap hz,he,θ,n⟩

lemma burst_distance (F Q : ℝ) (z w : ℝ × ℝ) (t : ℝ) :
    |bursts F Q z t - bursts F Q w t| ≤ dist z w := by
  unfold bursts
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [show F*t-z.2-(F*t-w.2)=w.2-z.2 by ring,abs_sub_comm,
      Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right _ _

lemma burst_order (F Q : ℝ) (ha : z.1 ≤ w.1) (hb : w.2 ≤ z.2) (t : ℝ) :
    bursts F Q z t ≤ bursts F Q w t :=
  max_le_max (min_le_min ha le_rfl) (min_le_min le_rfl (sub_le_sub_left hb _))

/-- If the allocations are ordered, cumulative losses cross at most once in sign. -/
theorem Window.one_crossing (h : Window T F Q) (hz : z ∈ rectangle T F Q)
    (hw : w ∈ rectangle T F Q) (ha : z.1 ≤ w.1) :
    ∃ s ∈ Icc 0 T, (∀ t ∈ Icc 0 s, bursts F Q z t ≤ bursts F Q w t) ∧
      (∀ t ∈ Icc s T, bursts F Q w t ≤ bursts F Q z t) := by
  rcases le_total w.2 z.2 with hb|hb
  · refine ⟨T,right_mem_Icc.mpr h.duration.1,fun t _ => burst_order F Q ha hb t,?_⟩
    intro t ht
    rw [ht.2.antisymm ht.1,h.finish hz,h.finish hw]
  let s := (w.1+z.2)/F
  have hs : s ∈ Icc 0 T :=
    ⟨div_nonneg (add_nonneg hw.1.1 hz.2.1) h.rate.le,
      (div_le_iff₀ h.rate).mpr (by linarith [hw.1.2,hz.2.2])⟩
  refine ⟨s,hs,?_,?_⟩
  · intro t ht
    have hh := (le_div_iff₀ h.rate).mp ht.2
    exact le_max_of_le_left (max_le (min_le_min ha le_rfl)
      (min_le_of_right_le (le_min (by linarith) (sub_le_self _ hz.2.1))))
  · intro t ht
    have hh := (div_le_iff₀ h.rate).mp ht.1
    exact le_max_of_le_right (max_le
      (min_le_of_left_le (le_min hw.1.2 (by linarith)))
      (min_le_min le_rfl (sub_le_sub_left hb _)))

end Wind
