import FullOrbit.Path
import FullOrbit.PathOpen
import HalfOrbit.SelectGrid

/-! A common time window for nearby physical pulse pairs. Both the
switch times and the observation time may vary. -/

noncomputable section
namespace FullOrbit
open Set Real OrbitLoss Wind

def mass (F : ℝ) (z : S) := F * (z.2.1 - z.1 + (z.2.2.2 - z.2.2.1))

def choice (F : ℝ) (z : S) : Choice := (z.1,F * (z.2.1-z.1),F * (z.2.2.1-z.2.1))

def cuts (θ : ℝ → ℝ) (z : S) : S := (θ z.1,θ z.2.1,θ z.2.2.1,θ z.2.2.2)

structure Interior (T F : ℝ) (z : S) : Prop where
  start : 0 < z.1
  first : z.1 < z.2.1
  gap : z.2.1 < z.2.2.1
  second : z.2.2.1 < z.2.2.2
  finish : z.2.2.2 < T
  loss : mass F z < 1

variable {T F : ℝ} {z w : S}

lemma Interior.longer (h : Interior T F z) {H : ℝ} (ht : T ≤ H) : Interior H F z :=
  {h with finish := h.finish.trans_le ht}

lemma Interior.time (h : Interior T F z) : 0 < T :=
  h.start.trans (h.first.trans (h.gap.trans (h.second.trans h.finish)))

lemma Interior.parameters (h : Interior T F z) (hf : 0 < F) :
    choice F z ∈ Wind.parameters T F (mass F z) := by
  have ha := mul_pos hf (sub_pos.mpr h.first)
  have hb := mul_pos hf (sub_pos.mpr h.gap)
  have hc := mul_pos hf (sub_pos.mpr h.second)
  have hd := mul_pos hf (sub_pos.mpr h.finish)
  refine ⟨⟨h.start.le,(h.first.trans (h.gap.trans (h.second.trans h.finish))).le⟩,
    ⟨ha.le,?_⟩,⟨hb.le,?_⟩⟩ <;> dsimp [choice,mass] <;> linarith

lemma Interior.cap (h : Interior T F z) (hf : 0 < F) :
    Capped T F id (pulse F (mass F z) (choice F z)) := by
  have hz := h.parameters hf
  refine ⟨HalfOrbit.wait hz hz.1.1,?_⟩
  intro s t _ hst _
  rw [id_eq,id_eq,pulse_pos hf hz,pulse_pos hf hz]
  have hx := mul_nonneg hf.le (sub_nonneg.mpr hst)
  have hy := mul_le_mul_of_nonneg_left (sub_le_sub_right hst (choice F z).1) hf.le
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (max_le_max (min_le_min le_rfl hy)
      (min_le_min le_rfl (sub_le_sub_right hy _))))
  rw [sub_le_iff_le_add,add_comm (F * _),bursts,bursts,← max_add_add_right,
    ← max_add_add_right,← min_add_add_right,← min_add_add_right]
  exact max_le_max (le_add_of_nonneg_right hx)
    (max_le_max (min_le_min (le_add_of_nonneg_right hx) (by linarith))
      (min_le_min (le_add_of_nonneg_right hx) (by linarith)))

lemma Interior.total (h : Interior T F z) (hf : 0 < F) :
    pulse F (mass F z) (choice F z) T = mass F z :=
  HalfOrbit.finish (h.parameters hf)

lemma Interior.law (h : Interior T F z) (hf : 0 < F) :
    LongWind.Law T (pulse F (mass F z) (choice F z)) :=
  LongWind.of_cap hf.le (h.cap hf) ((h.total hf).trans_le h.loss.le)

namespace Chart

def domain (F : ℝ) : Set S := {z | Interior (2*π) F z}

lemma domain_open (F : ℝ) : IsOpen (domain F) := by
  have e : domain F = {z : S | 0 < z.1} ∩ ({z | z.1 < z.2.1} ∩
      ({z | z.2.1 < z.2.2.1} ∩ ({z | z.2.2.1 < z.2.2.2} ∩
      ({z | z.2.2.2 < 2*π} ∩ {z | mass F z < 1})))) := by
    ext z
    constructor
    · intro (h : Interior (2*π) F z)
      exact ⟨h.start,h.first,h.gap,h.second,h.finish,h.loss⟩
    rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩
  rw [e]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals first | fun_prop | unfold mass; fun_prop

abbrev Triple := ℝ × ℝ × ℝ

/-- A common physical solution for each admissible schedule. -/
structure Family (F : ℝ) where
  angle : S → ℝ → ℝ
  radius : S → ℝ → ℝ
  speed : S → ℝ → ℝ
  rate : 0 < F
  run : ∀ z ∈ domain F, Newton (2*π) (angle z) (pulse F (mass F z) (choice F z))
    (radius z) (speed z)

theorem family (hf : 0 < F) : Nonempty (Family F) := by
  have exists_run (z : S) (hz : z ∈ domain F) :
      ∃ θ r p, Newton (2*π) θ (pulse F (mass F z) (choice F z)) r p :=
    LongWind.exists_motion (by positivity) (Interior.law hz hf)
  choose! θ r p n using exists_run
  exact ⟨θ,r,p,hf,n⟩

private def spread (F : ℝ) (z w : S) : ℝ :=
  (F+1)*dist (choice F z) (choice F w) + |mass F z - mass F w|

private lemma pulse_spread (hf : 0 < F) (z w : S) (s : ℝ) :
    |pulse F (mass F z) (choice F z) s - pulse F (mass F w) (choice F w) s| ≤
      spread F z w := by
  refine (abs_sub_le _ (pulse F (mass F z) (choice F w) s) _).trans
    (add_le_add (pulse_distance hf _ _ _ _) ?_)
  unfold pulse bursts
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))

variable (B : Family F)

def Family.state (z : S) (t : ℝ) : Triple := (B.angle z t,B.radius z t,B.speed z t)

private lemma Family.bound (hz : z ∈ domain F) (hw : w ∈ domain F) {t : ℝ}
    (ht : t ∈ Icc 0 (2*π)) :
    dist (B.state z t) (B.state w t) ≤ (1+2*(2*π))*exp (10*(2*π))*spread F z w := by
  have hf := B.rate
  have hδ : 0 ≤ spread F z w := by unfold spread; positivity
  have hl := HalfOrbit.stability ((B.run z hz).restrict ht.2) ((B.run w hw).restrict ht.2)
    ((Interior.cap hz hf).restrict ht.2) ((Interior.cap hw hf).restrict ht.2)
    ht.1 hf ((Interior.law hz hf).bounds ht).2 ((Interior.law hw hf).bounds ht).2 hδ
    (fun s _ => pulse_spread hf z w s)
  simp only [state,Prod.dist_eq,Real.dist_eq]
  exact hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith [ht.2]) (exp_le_exp.mpr (by linarith [ht.2]))
      (exp_pos _).le (by positivity)) hδ)

theorem Family.cont : ContinuousOn (fun u : S × ℝ => B.state u.1 u.2)
    (domain F ×ˢ Icc 0 (2*π)) := by
  apply Metric.continuousOn_iff.mpr
  rintro ⟨w,t⟩ ⟨hw,ht⟩ ε he
  have ch : Continuous (fun z => (1+2*(2*π))*exp (10*(2*π))*spread F z w) := by
    unfold spread choice mass
    fun_prop
  obtain ⟨a,ha,ca⟩ := Metric.continuous_iff.mp ch w (ε/2) (by positivity)
  have cs : ContinuousOn (B.state w) (Icc 0 (2*π)) :=
    (B.run w hw).turn.cont.prodMk ((B.run w hw).cr.prodMk (B.run w hw).cp)
  obtain ⟨b,hb,cb⟩ := Metric.continuousOn_iff.mp cs t ht (ε/2) (by positivity)
  refine ⟨min a b,lt_min ha hb,?_⟩
  rintro ⟨z,s⟩ ⟨hz,hs⟩ h
  rw [Prod.dist_eq] at h
  have h₁ := ca z ((le_max_left _ _).trans_lt ((lt_min_iff.mp h).1))
  have h₂ := cb s hs ((le_max_right _ _).trans_lt ((lt_min_iff.mp h).2))
  have hw' : spread F w w = 0 := by simp [spread]
  rw [hw',mul_zero,Real.dist_eq,sub_zero] at h₁
  refine (dist_triangle _ (B.state w s) _).trans_lt ?_
  exact (add_lt_add ((B.bound hz hw hs).trans_lt ((le_abs_self _).trans_lt h₁)) h₂).trans_eq
    (add_halves ε)

end Chart
end FullOrbit
