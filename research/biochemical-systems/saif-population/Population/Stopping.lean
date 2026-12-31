import Population.Calibration
import Population.Intervals

/-! # Exact adaptive stopping with no uniform bound on the number of rounds

At each width read the population means of a lower and upper ramp.
For either type of off-boundary mixture the two answers eventually
agree exactly. Every round gives bounds, so an earlier match also
gives the exact fraction.
-/

namespace Population
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def lower (c T k h a : ℝ) := ramp h (score k c T a)
def upper (c T k h a : ℝ) := ramp h (score k c T a + h)

def Settles (c T k : ℝ) (E : Reader) : Prop :=
  (∀ h : ℝ, 0 < h →
    E (lower c T k h) ≤ E (tracking T) ∧ E (tracking T) ≤ E (upper c T k h)) ∧
  ∀ᶠ n : ℕ in atTop,
    E (lower c T k ((1/2)^n)) = E (upper c T k ((1/2)^n))

variable {l c t T k h : ℝ}

private theorem unit_average {f : Probe} (ne : t ≠ c) (box : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    average c f t ∈ Icc (0 : ℝ) 1 := by
  simp only [average, ne, ↓reduceIte]
  have size := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := half c t) (b := t) (f := f) (C := 1)
    (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (box x).1]; exact (box x).2)
  rw [Real.norm_eq_abs, one_mul] at size
  refine ⟨?_, ?_⟩
  · rcases le_total (half c t) t with left | right
    · exact div_nonneg (intervalIntegral.integral_nonneg_of_forall left fun x => (box x).1)
        (sub_nonneg.mpr left)
    rw [intervalIntegral.integral_symm]
    exact div_nonneg_of_nonpos (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg_of_forall right fun x => (box x).1)) (sub_nonpos.mpr right)
  exact (le_abs_self _).trans (by rw [abs_div]; exact div_le_one_of_le₀ size (abs_nonneg _))

private theorem side_sign (w : Crossing l c T) (kn : 0 ≤ k) (ht : t ∈ sides l c T) :
    (above c t = 0 ∧ score k c T t < 0) ∨ (above c t = 1 ∧ 0 < score k c T t) := by
  have inside := Ioo_subset_Icc_self (w.label ht).2.2.2
  rcases ht with left | right
  · have sign := w.score_order kn inside w.cut left.2
    rw [Crossing.score_zero] at sign
    exact Or.inl ⟨by simp [above,left.2.not_gt], sign⟩
  have sign := w.score_order kn w.cut inside right.1
  rw [Crossing.score_zero] at sign
  exact Or.inr ⟨by simp [above,right.1], sign⟩

private theorem component_bounds (w : Crossing l c T) (kn : 0 ≤ k)
    (ht : t ∈ sides l c T) (hp : 0 < h) :
    average c (lower c T k h) t ≤ above c t ∧ above c t ≤ average c (upper c T k h) t := by
  have ne : t ≠ c := ht.elim (fun p => p.2.ne) (fun p => p.1.ne')
  rcases side_sign w kn ht with ⟨left,_⟩ | ⟨right,_⟩
  · rw [left]
    refine ⟨le_of_eq (average_const ne ?_), (unit_average ne (fun x => ramp_range _ _)).1⟩
    intro x hx
    obtain ⟨mem, eq⟩ := same_side ht hx
    rcases side_sign w kn mem with ⟨_,sign⟩ | ⟨out,_⟩
    · exact ramp_low hp sign.le
    linarith only [left,eq,out]
  rw [right]
  refine ⟨(unit_average ne (fun x => ramp_range _ _)).2, ge_of_eq (average_const ne ?_)⟩
  intro x hx
  obtain ⟨mem, eq⟩ := same_side ht hx
  rcases side_sign w kn mem with ⟨out,_⟩ | ⟨_,sign⟩
  · linarith only [right,eq,out]
  exact ramp_high hp (by linarith only [sign])

private theorem component_stop (w : Crossing l c T) (kn : 0 ≤ k) (ht : t ∈ sides l c T) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ uIcc (half c t) t,
      lower c T k ((1/2)^n) x = upper c T k ((1/2)^n) x := by
  have mh := (same_side ht (left_mem_uIcc : half c t ∈ uIcc (half c t) t)).1
  have sign := side_sign w kn mh
  have d : 0 < |score k c T (half c t)| := abs_pos.mpr
    (sign.elim (fun p => p.2.ne) (fun p => p.2.ne'))
  have tends := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [tends.eventually (gt_mem_nhds d)] with n small
  have hn : 0 < (1/2 : ℝ)^n := by positivity
  intro x hx
  have xm := Ioo_subset_Icc_self (w.label (same_side ht hx).1).2.2.2
  have mid := Ioo_subset_Icc_self (w.label mh).2.2.2
  change (1/2 : ℝ)^n < |score k c T (half c t)| at small
  rcases ht with left | right
  · have low := w.score_order kn mid w.cut (show half c t < c by unfold half; linarith [left.2])
    rw [Crossing.score_zero] at low
    rw [abs_of_neg low] at small
    rw [uIcc_of_ge (show t ≤ half c t by unfold half; linarith [left.2])] at hx
    have le := (w.score_order kn).monotoneOn xm mid hx.2
    exact (ramp_low hn (le.trans low.le)).trans
      (ramp_low hn (by linarith only [le,small])).symm
  have high := w.score_order kn w.cut mid (show c < half c t by unfold half; linarith [right.1])
  rw [Crossing.score_zero] at high
  rw [abs_of_pos high] at small
  rw [uIcc_of_le (show half c t ≤ t by unfold half; linarith [right.1])] at hx
  have le := (w.score_order kn).monotoneOn mid xm hx.1
  exact (ramp_high hn (small.le.trans le)).trans
    (ramp_high hn (by linarith only [le,high])).symm

/-- Both readings are continuous probes at every positive width.
No positive minimum clearance needs to be supplied in advance. -/
theorem stop_both (w : Crossing l c T) (kn : 0 ≤ k) {p : Mix}
    (off : p.Supported (sides l c T)) :
    Settles c T k p.mean ∧ Settles c T k (spread c p) := by
  have good : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ x ∈ uIcc (half c (p.time i)) (p.time i),
      lower c T k ((1/2)^n) x = upper c T k ((1/2)^n) x :=
    eventually_all.mpr fun i => component_stop w kn (off i)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h hp
    have valid : p.Supported (Icc l T) := fun i =>
      Ioo_subset_Icc_self (w.label (off i)).2.2.2
    unfold lower upper
    simpa only [add_zero, sub_zero] using
      w.ramp_bounds kn hp valid (score k c T) (e := 0) (by simp)
  · filter_upwards [good] with n eq
    exact p.congr fun i => eq i _ right_mem_uIcc
  · intro h hp
    rw [spread_tracking w off]
    exact ⟨p.mono fun i => (component_bounds w kn (off i) hp).1,
      p.mono fun i => (component_bounds w kn (off i) hp).2⟩
  filter_upwards [good] with n eq
  apply p.congr
  intro i
  have ne : p.time i ≠ c := (off i).elim (fun h => h.2.ne) (fun h => h.1.ne')
  simp only [average, ne, ↓reduceIte]
  rw [intervalIntegral.integral_congr (show EqOn _ _ _ from fun x hx => eq i x hx)]

end
end Population
