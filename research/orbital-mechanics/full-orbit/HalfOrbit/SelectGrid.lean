import HalfOrbit.Continuity
import HalfOrbit.Observations

/-!
# The family of all delayed pulse pairs

A triple specifies delay, first loss and unused capacity between pulses.
Read each trajectory in order of comparison, namely minus swept angle,
radius, then minus radial velocity.
-/

noncomputable section
namespace HalfOrbit
open Set Real Wind OrbitLoss

variable {T F Q d t : ℝ} {z w : Choice} {A B C : Choice → ℝ}

lemma Frame.compact (h : Frame T F Q) : IsCompact (parameters T F Q) := by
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

lemma wait (hz : z ∈ parameters T F Q) (ht : t ≤ z.1) :
    pulse F Q z t = 0 := by
  rw [pulse,max_eq_right (sub_nonpos.mpr ht),bursts,mul_zero,min_eq_right hz.2.1.1]
  exact max_eq_left (min_le_of_right_le (sub_nonpos.mpr hz.2.2.1))

lemma finish (hz : z ∈ parameters T F Q) : pulse F Q z T = Q := by
  rw [pulse,max_eq_left (sub_nonneg.mpr hz.1.2),bursts,
    min_eq_left (show Q ≤ F*(T-z.1)-z.2.2 by linarith [hz.2.2.2])]
  exact max_eq_right (min_le_of_left_le hz.2.1.2)

lemma Frame.cap (h : Frame T F Q) (hz : z ∈ parameters T F Q) :
    Capped T F id (pulse F Q z) := by
  refine ⟨wait hz hz.1.1,?_⟩
  intro s t _ hst _
  rw [id_eq,id_eq,pulse_pos h.rate hz,pulse_pos h.rate hz]
  have hx := mul_nonneg h.rate.le (sub_nonneg.mpr hst)
  have hy := mul_le_mul_of_nonneg_left (sub_le_sub_right hst z.1) h.rate.le
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (max_le_max (min_le_min le_rfl hy)
      (min_le_min le_rfl (sub_le_sub_right hy _))))
  rw [sub_le_iff_le_add,add_comm (F * _),bursts,bursts,← max_add_add_right,
    ← max_add_add_right,← min_add_add_right,← min_add_add_right]
  exact max_le_max (le_add_of_nonneg_right hx)
    (max_le_max (min_le_min (le_add_of_nonneg_right hx) (by linarith))
      (min_le_min (le_add_of_nonneg_right hx) (by linarith)))

structure Grid (T F Q : ℝ) (A B C : Choice → ℝ) : Prop where
  read : ∀ z ∈ parameters T F Q, Reading T F Q (pulse F Q z) (A z) (B z) (C z)
  ca : ContinuousOn A (parameters T F Q)
  cb : ContinuousOn B (parameters T F Q)
  cc : ContinuousOn C (parameters T F Q)

lemma Frame.grid (h : Frame T F Q) : ∃ A B C, Grid T F Q A B C := by
  have hf := h.rate
  have ht := h.duration.1
  have runs (z : Choice) (hz : z ∈ parameters T F Q) :
      ∃ θ r p, Newton T θ (pulse F Q z) r p := by
    obtain ⟨θ,r,p,n,_⟩ := LongWind.well_posed ht hf.le (h.cap hz) ((finish hz).trans_le h.loss.2.le)
    exact ⟨θ,r,p,n⟩
  choose! θ r p n using runs
  let A := fun z => -θ z T
  let B := fun z => r z T
  let C := fun z => -p z T
  have hc : ContinuousOn (fun z => (A z,B z,C z)) (parameters T F Q) := by
    apply LipschitzOnWith.continuousOn (K := ⟨(1+2*T)*exp (10*T)*(F+1),by positivity⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |A z - A w| (max |B z - B w| |C z - C w|) ≤
      (1+2*T)*exp (10*T)*(F+1)*dist z w
    unfold A B C
    rw [neg_sub_neg,neg_sub_neg,abs_sub_comm (θ w T),abs_sub_comm (p w T),mul_assoc _ (F+1)]
    exact stability (n z hz) (n w hw) (h.cap hz) (h.cap hw) ht hf
      ((finish hz).trans_le h.loss.2.le) ((finish hw).trans_le h.loss.2.le)
      (by positivity) (fun t _ => pulse_distance hf z w Q t)
  exact ⟨A,B,C,fun z hz => ⟨h.cap hz,finish hz,_,_,_,n z hz,rfl,rfl,rfl⟩,hc.fst,hc.snd.fst,hc.snd.snd⟩

lemma Grid.order (g : Grid T F Q A B C) (o : Orders T F Q)
    (hz : z ∈ parameters T F Q) (hw : w ∈ parameters T F Q)
    (hl : ∀ t ∈ Icc 0 T, pulse F Q z t ≤ pulse F Q w t) :
    A z ≤ A w ∧ (A z = A w → B z = B w) := by
  have d := g.read z hz
  have e := g.read w hw
  obtain ⟨lo,eq⟩ := o.ordered d e hl
  refine ⟨lo,?_⟩
  intro ha
  have ht := hz.1.1.trans hz.1.2
  have h₀ := left_mem_Icc.mpr ht
  have hh (t : ℝ) (h : t ∈ Icc 0 0) : pulse F Q w t ≤ pulse F Q z t :=
    (eq ha ⟨h.1,h.2.trans ht⟩).ge
  exact ((o.crossed e d ha.symm h₀ hh hl).1).antisymm
    (o.crossed d e ha h₀ (fun t h => hl t ⟨h.1,h.2.trans ht⟩) (fun _ h => (eq ha h).ge)).1

end HalfOrbit
