import Sampling.Controller
import Sampling.Data

/-! # The initial ordering of two switch responses

During the first tenth of a time unit after the earlier switch,
the earlier total is weakly higher and its free level weakly lower.
No minimum precursor or minimum signal at the switch is imposed.
-/

namespace Sampling
open SAIF Readout Set Real Segment
noncomputable section

variable {a b T t u h : ℝ} {X Y : ℝ → State}

theorem retained_positive (hh : h ≤ 1/5) : 0 < retained h := by
  have high : exp (4*h) < 5/2 := by
    by_contra! big
    have low := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5/2) big 5
    rw [← exp_nat_mul] at low
    have mid : exp ((5:ℕ) * (4*h)) ≤ exp ((4:ℕ) * (1:ℝ)) :=
      exp_le_exp.mpr (by norm_num; linarith)
    rw [exp_nat_mul 1] at mid
    have cap := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] :
      exp 1 ≤ 3) 4
    have impossible := low.trans (mid.trans cap)
    norm_num at impossible
  unfold retained
  linarith

private theorem short_exp (hh : h ≤ 3/5) : exp h ≤ 2 := by
  by_contra! big
  have low := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) big.le 5
  rw [← exp_nat_mul] at low
  have mid : exp ((5:ℕ) * h) ≤ exp ((3:ℕ) * (1:ℝ)) :=
    exp_le_exp.mpr (by norm_num; linarith)
  rw [exp_nat_mul 1] at mid
  have cap := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] :
    exp 1 ≤ 3) 3
  linarith only [low, mid, cap]

/-- At first the total in the earlier run cannot fall below the other one.
At a weighted maximum Q is positive or zero, and it cannot lose this sign
within a fifth of a time unit. -/
theorem Pair.totalOrder (p : Pair a b X Y) (ht : t ∈ Icc a 100) (short : t-a ≤ 1/5) :
    0 ≤ Q X Y t := by
  obtain ⟨M, e, r, hr, eq⟩ := contact p ⟨p.ha.1, le_rfl⟩ ht.1 ht.2
  have inc := e.zMono hr (right_mem_Icc.mpr ht.1) hr.2
  have growth : W a M t ≤ W a M r * exp (4*(t-a)) := by
    unfold W
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hr.1])) e.nonneg
  have low := mul_nonneg (e.pos r) (retained_positive short).le
  unfold retained at low
  unfold Z at inc
  linarith only [growth, inc, eq, low]

/-- Local comparison begins at the earlier switch. -/
structure Recent (a b T : ℝ) (X Y : ℝ → State) : Prop extends Pair a b X Y where
  stop : T ≤ 100
  short : T-a ≤ 1/10

namespace Recent

theorem sub (w : Recent a b T X Y) : Icc a T ⊆ Icc (0 : ℝ) 100 :=
  Icc_subset_Icc w.ha.1 w.stop

theorem initial (w : Recent a b T X Y) : X a = Y a :=
  w.sharedStart ⟨w.ha.1, le_rfl⟩

theorem restrict (w : Recent a b T X Y) (ut : u ≤ T) : Recent a b u X Y :=
  ⟨w.toPair, ut.trans w.stop, by linarith [w.short]⟩

theorem qPos (w : Recent a b T X Y) (ht : t ∈ Icc a T) : 0 ≤ Q X Y t :=
  w.totalOrder ⟨ht.1, ht.2.trans w.stop⟩ (by linarith [ht.2, w.short])

private theorem lower {l r A B : ℝ} (w : Recent a b T X Y) (seg : Segment X Y l r A B)
    (ht : t ∈ Icc l r) (time : t ∈ Icc a T) :
    -(decay X Y A t) * C X Y t ≤ cRate X Y A B t := by
  have input := mul_nonneg (seg.vacancies t ht).1 (w.qPos time)
  have f : 0 ≤ forcing Y A B t :=
    mul_nonneg (sub_nonneg.mpr seg.order) (seg.py t ht 1).1
  unfold cRate
  linarith only [input, f]

theorem cPos (w : Recent a b T X Y) (ht : t ∈ Icc a T) : 0 ≤ C X Y t := by
  have cmp : ∀ u ∈ Icc a T, -C X Y u ≤ 0 := by
    refine w.fence (f := fun u => -C X Y u) w.ha.1 w.stop (by simp [C, w.initial]) ?_
    intro l r A B sub seg u hu
    refine ⟨_, (seg.occDiff u hu).neg, ?_⟩
    intro ex
    have dn : 0 ≤ decay X Y A u := by
      unfold decay
      linarith [(seg.vacancies u hu).1, (seg.py u hu 1).1]
    linarith only [w.lower seg hu (sub hu), mul_nonneg dn ex.le]
  exact neg_nonpos.mp (cmp t ht)

theorem cSlope {l r A B : ℝ} (w : Recent a b T X Y) (seg : Segment X Y l r A B)
    (ht : t ∈ Icc l r) (time : t ∈ Icc a T) :
    -(29/5) * C X Y t ≤ cRate X Y A B t := by
  have dp : decay X Y A t ≤ 29/5 := by
    unfold decay
    linarith [(seg.vacancies t ht).2, w.peakY t (w.sub time)]
  linarith only [w.lower seg ht time, mul_le_mul_of_nonneg_right dp (w.cPos time)]

/-- A past occupancy difference is at most twice the current one. -/
theorem history (w : Recent a b T X Y) (hu : u ∈ Icc a T) :
    C X Y u ≤ 2 * C X Y T := by
  let L (t : ℝ) := C X Y u * exp (-(29/5)*(t-u))
  have cmp : ∀ t ∈ Icc u T, L t - C X Y t ≤ 0 := by
    refine w.fence (f := fun t => L t - C X Y t) (w.sub hu).1 w.stop (by simp [L]) ?_
    intro l r A B sub seg t ht
    have time : t ∈ Icc a T := ⟨hu.1.trans (sub ht).1, (sub ht).2⟩
    have dl : HasDerivWithinAt L (-(29/5)*L t) (Icc l r) t := by
      rw [show -(29/5)*L t = C X Y u * (exp (-(29/5)*(t-u)) * (-(29/5)*1)) by
        unfold L; ring]
      exact ((((hasDerivWithinAt_id t (Icc l r)).sub_const u).const_mul
        (-(29/5))).exp).const_mul (C X Y u)
    refine ⟨_, dl.sub (seg.occDiff t ht), ?_⟩
    intro ex
    linarith only [w.cSlope seg ht time, ex]
  have low := sub_nonpos.mp (cmp T ⟨hu.2, le_rfl⟩)
  unfold L at low
  rw [neg_mul, exp_neg, ← div_eq_mul_inv] at low
  have small := short_exp (show 29/5*(T-u) ≤ 3/5 by linarith [hu.1, w.short])
  linarith only [(div_le_iff₀ (exp_pos _)).mp low, mul_le_mul_of_nonneg_left small
    (w.cPos (right_mem_Icc.mpr (hu.1.trans hu.2)))]

/-- The remaining precursor gap, once the total has been separated from
occupancy, costs at most 0.11 times an occupancy ceiling. -/
theorem upper {B : ℝ} (w : Recent a b T X Y) (pos : 0 ≤ B)
    (occ : ∀ u ∈ Icc a T, C X Y u ≤ B) :
    ∀ u ∈ Icc a T, Q X Y u ≤ 91/100 * B * (u-a) := by
  have input (u : ℝ) (hu : u ∈ Icc a T) : Y u 1 - X u 1 ≤ B := by
    linarith only [free_gap X Y u, w.qPos hu, occ u hu]
  have x := precursor_ramp w.hy w.hx (Or.inr w.toPair) w.initial.symm w.ha.1 w.stop pos input
  have cmp : ∀ u ∈ Icc a T, Q X Y u - 91/100 * B * (u-a) ≤ 0 := by
    refine w.fence (f := fun u => Q X Y u - 91/100 * B * (u-a)) w.ha.1 w.stop
      (by simp [Q, total, w.initial]) ?_
    intro l r A L sub seg u hu
    have time := sub hu
    have ramp := ((hasDerivWithinAt_id u (Icc l r)).sub_const a).const_mul (91/100 * B)
    refine ⟨_, (seg.totalDiff u hu).sub ramp, ?_⟩
    intro _
    have small : (u-a)^2 ≤ (1/10 : ℝ)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr time.1) (by linarith [time.2, w.short]) 2
    unfold qRate
    linarith only [x u time, mul_le_mul_of_nonneg_left small pos, w.qPos time, occ u time]
  exact fun u hu => sub_nonpos.mp (cmp u hu)

theorem orderRatio (w : Recent a b T X Y) (ht : t ∈ Icc a T) :
    Q X Y t ≤ 1/5 * C X Y t := by
  have r := w.restrict ht.2
  have cap := r.upper (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (w.cPos ht))
    (fun _ hu => r.history hu) t ⟨ht.1, le_rfl⟩
  linarith only [cap, mul_le_mul_of_nonneg_left r.short (w.cPos ht), w.cPos ht]

theorem freeOrder (w : Recent a b T X Y) (ht : t ∈ Icc a T) : X t 1 ≤ Y t 1 := by
  linarith only [w.orderRatio ht, free_gap X Y t, w.cPos ht]

theorem precursorOrder (w : Recent a b T X Y) (ht : t ∈ Icc a T) : Y t 0 ≤ X t 0 := by
  have h := precursor_ramp w.hx w.hy (Or.inl w.toPair) w.initial w.ha.1 w.stop (le_refl 0)
    (fun _ hu => sub_nonpos.mpr (w.freeOrder hu)) t ht
  linarith only [h]

end Recent
end
end Sampling
