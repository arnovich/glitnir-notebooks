import Wind.Pulses

/-!
# Two pulses with an optional initial wait

A parameter is a triple (d,a,b). Here d is a time, a is a loss and b is
the loss capacity left unused between the two pulses. The active times
are a/F and (Q−a)/F, the gap lasts b/F, and the final coast absorbs
whatever time remains.
-/

noncomputable section
namespace Wind
open Set Real OrbitLoss

abbrev Choice := ℝ × ℝ × ℝ

def parameters (T F Q : ℝ) : Set Choice :=
  {z | z.1 ∈ Icc 0 T ∧ z.2 ∈ rectangle (T-z.1) F Q}

def pulse (F Q : ℝ) (z : Choice) (t : ℝ) := bursts F Q z.2 (max (t-z.1) 0)

def Arrives (T F Q M V A : ℝ) :=
  ∃ q θ r p, Capped T F id q ∧ q T = Q ∧ Newton T θ q r p ∧
    r T = M ∧ p T = V ∧ θ T = A

def DelayedPulses (T F Q M V A : ℝ) :=
  ∃ z ∈ parameters T F Q, ∃ θ r p, Newton T θ (pulse F Q z) r p ∧
    r T = M ∧ p T = V ∧ θ T = A

variable {T F Q d : ℝ} {z w : Choice} {θ r p : ℝ → ℝ}

lemma Window.shorter (h : Window T F Q) (hz : z ∈ parameters T F Q) :
    Window (T-z.1) F Q :=
  ⟨⟨sub_nonneg.mpr hz.1.2,(sub_le_self T hz.1.1).trans h.duration.2⟩,
    h.rate,h.loss,sub_nonneg.mp (hz.2.2.1.trans hz.2.2.2)⟩

lemma Window.compact (h : Window T F Q) : IsCompact (parameters T F Q) := by
  have he : parameters T F Q = (Icc 0 T ×ˢ rectangle T F Q) ∩
      {z | z.2.2 ≤ F*(T-z.1)-Q} := by
    ext z
    constructor
    · rintro ⟨hd,ha,hb⟩
      have hh := mul_le_mul_of_nonneg_left (sub_le_self T hd.1) h.rate.le
      exact ⟨⟨hd,ha,hb.1,hb.2.trans (sub_le_sub_right hh Q)⟩,hb.2⟩
    · rintro ⟨⟨hd,ha,hb⟩,hle⟩
      exact ⟨hd,ha,hb.1,hle⟩
  rw [he]
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
  exact isClosed_le (continuous_snd.comp continuous_snd)
    ((continuous_const.mul (continuous_const.sub continuous_fst)).sub continuous_const)

lemma wait_time {s t : ℝ} (hd : d ≤ T) (hst : s ≤ t) (ht : t ≤ T) :
    0 ≤ max (s-d) 0 ∧ max (s-d) 0 ≤ max (t-d) 0 ∧
    max (t-d) 0 ≤ T-d ∧ max (t-d) 0 - max (s-d) 0 ≤ t-s := by
  refine ⟨le_max_right _ _,max_le_max (sub_le_sub_right hst d) le_rfl,
    max_le (sub_le_sub_right ht d) (sub_nonneg.mpr hd),?_⟩
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (s-d) 0]) (by linarith [le_max_right (s-d) 0])

lemma Window.wait (h : Window T F Q) (hz : z ∈ parameters T F Q) {t : ℝ} (ht : t ≤ z.1) :
    pulse F Q z t = 0 := by
  rw [pulse,max_eq_right (sub_nonpos.mpr ht)]
  exact ((h.shorter hz).cap hz.2).start

lemma Window.delayed_cap (h : Window T F Q) (hz : z ∈ parameters T F Q) :
    Capped T F id (pulse F Q z) := by
  refine ⟨h.wait hz hz.1.1,?_⟩
  intro s t _ hst ht
  obtain ⟨hl,hm,hu,hw⟩ := wait_time hz.1.2 hst ht
  obtain ⟨ha,hb⟩ := ((h.shorter hz).cap hz.2).change hl hm hu
  exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_left hw h.rate.le)⟩

lemma Window.delayed_finish (h : Window T F Q) (hz : z ∈ parameters T F Q) :
    pulse F Q z T = Q := by
  rw [pulse,max_eq_left (sub_nonneg.mpr hz.1.2)]
  exact (h.shorter hz).finish hz.2

lemma Window.delayed_track (h : Window T F Q) (hz : z ∈ parameters T F Q)
    (n : Newton T θ (pulse F Q z) r p) :
    Track T F (pulse F Q z) r p :=
  ⟨h.delayed_cap hz,(h.delayed_finish hz).trans_lt h.loss.2,θ,n⟩

lemma Window.delayed_run (h : Window T F Q) (hz : z ∈ parameters T F Q) :
    ∃ θ r p, Newton T θ (pulse F Q z) r p :=
  time_solution h.duration h.rate.le (h.delayed_cap hz) ((h.delayed_finish hz).trans_lt h.loss.2)

lemma pulse_pos (hf : 0 < F) (hz : z ∈ parameters T F Q) (t : ℝ) :
    pulse F Q z t = max 0 (bursts F Q z.2 (t-z.1)) := by
  rcases le_total 0 (t-z.1) with ht|ht
  · rw [pulse,max_eq_left ht]
    exact (max_eq_right (le_max_of_le_left (le_min hz.2.1.1 (mul_nonneg hf.le ht)))).symm
  have hv := mul_nonpos_of_nonneg_of_nonpos hf.le ht
  have he : bursts F Q z.2 (t-z.1) ≤ 0 :=
    max_le (min_le_of_right_le hv) (min_le_of_right_le (by linarith [hz.2.2.1]))
  rw [max_eq_left he,pulse,max_eq_right ht,bursts,mul_zero,min_eq_right hz.2.1.1]
  exact max_eq_left (min_le_of_right_le (sub_nonpos.mpr hz.2.2.1))

lemma pulse_distance (hf : 0 < F) (z w : Choice) (Q t : ℝ) :
    |pulse F Q z t - pulse F Q w t| ≤ (F+1)*dist z w := by
  let s := max (t-z.1) 0
  let u := max (t-w.1) 0
  have hi : |z.1-w.1| ≤ dist z w := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hs : |s-u| ≤ dist z w := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (by simp))
    rw [show t-z.1-(t-w.1) = -(z.1-w.1) by ring,abs_neg]
    exact hi
  have ha : |F*s - F*u| ≤ F*dist z w := by
    rw [← mul_sub,abs_mul,abs_of_pos hf]
    exact mul_le_mul_of_nonneg_left hs hf.le
  have hb : |bursts F Q z.2 s - bursts F Q z.2 u| ≤ F*dist z w := by
    unfold bursts
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ha)
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
      rwa [sub_sub_sub_cancel_right]
  have hc : dist z.2 w.2 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (bursts F Q z.2 u) _).trans
    (add_le_add hb ((burst_distance F Q z.2 w.2 u).trans hc))

end Wind
