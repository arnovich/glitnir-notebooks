import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import LipidPanel.Distortion

/-! # What approximate equality of retention odds would imply

For interior fractions the quotient s/(1−s) is the relative weight
of prior and incoming composition. Cross multiplication also tests the
endpoints, including simultaneous complete replacement.

We keep the same response factors and the same incoming compositions,
replace each pair of retained fractions by one common fraction,
and bound the induced change in the measurable ratios.
-/

namespace LipidPanel
noncomputable section

variable {ι : Type*} [Fintype ι] {L K D u v k : ℝ} {a b : ι → ℝ}
    {x y x' : Row ι} {m : ℕ → Row ι} {n : ℕ}

def OddsStep (L : ℝ) (x y : Row ι) : Prop :=
  ∃ (s r : ℝ) (z : ι → ℝ),
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧ CloseOdds L s r ∧
    (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 1 ∧
    y.pe = update s x.pe z ∧ y.pg = update r x.pg z

def OddsFits (n : ℕ) (k : ℝ) (a b : ι → ℝ) (m : ℕ → Row ι) (L : ℝ) : Prop :=
  1 ≤ k ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ ∃ x : ℕ → Row ι,
    (∀ t, t ≤ n → Composition (x t) ∧ Seen k a b (m t) (x t)) ∧
    ∀ t, t < n → OddsStep L (x t) (x (t+1))

private def Follows (D : ℝ) (x y : Row ι) : Prop :=
  Composition y ∧ ∃ u v, Control D u x.pe y.pe ∧ Control D v x.pg y.pg

private theorem new_total {s : ℝ} {a z : ι → ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : (∑ i, a i) ≤ 1) (hz : (∑ i, z i) ≤ 1) :
    (∑ i, update s a z i) ≤ 1 := by
  simp only [update, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hs')]

private theorem common_step (hk : 1 ≤ K) (near : L ≤ K^2)
    (hx : Composition x) (hx' : Composition x')
    (follow : Follows D x y) (step : OddsStep L x x') :
    ∃ y', Follows (D*K) x' y' ∧ Step y y' := by
  obtain ⟨s, r, z, hs, hs', hr, hr', odds, hz, hz', hp, hq⟩ := step
  have tight : CloseOdds (K^2) s r :=
    ⟨odds.1.trans (mul_le_mul_of_nonneg_right near (mul_nonneg hr (sub_nonneg.mpr hs'))),
     odds.2.trans (mul_le_mul_of_nonneg_right near (mul_nonneg hs (sub_nonneg.mpr hr')))⟩
  obtain ⟨t, u, v, ht, ht', c, d⟩ := tight.center hk hs hs' hr hr'
  obtain ⟨hy, _, _, A, B⟩ := follow
  let y' : Row ι := ⟨update t y.pe z, update t y.pg z⟩
  have P := A.next c hs hs' (fun i => (hx.1 i).1.le) hz
  have Q := B.next d hr hr' (fun i => (hx.1 i).2.le) hz
  rw [← hp] at P
  rw [← hq] at Q

  have pos : Positive y' := fun i =>
    ⟨(mul_pos P.1 (hx'.1 i).1).trans_le (P.2.2.2 i).1,
     (mul_pos Q.1 (hx'.1 i).2).trans_le (Q.2.2.2 i).1⟩
  have comp : Composition y' :=
    ⟨pos, new_total ht ht' hy.2.1 hz', new_total ht ht' hy.2.2 hz'⟩
  refine ⟨y', ⟨comp, _, _, P, Q⟩, t, fun i => (1-t) * z i, ht,
    fun i => mul_nonneg (sub_nonneg.mpr ht') (hz i), ?_, fun _ => ⟨rfl, rfl⟩⟩
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr ht')]

private theorem common_run {X : ℕ → Row ι} (hk : 1 ≤ K) (near : L ≤ K^2)
    (hx : ∀ t ≤ n, Composition (X t))
    (step : ∀ t < n, OddsStep L (X t) (X (t+1))) :
    ∃ Y : ℕ → Row ι, (∀ t ≤ n, Follows (K^t) (X t) (Y t)) ∧
      ∀ t < n, Step (Y t) (Y (t+1)) := by
  induction n with
  | zero =>
    refine ⟨X, ?_, by simp⟩
    intro t ht
    have eq := Nat.eq_zero_of_le_zero ht
    subst t
    refine ⟨hx 0 le_rfl, 1, 1, ?_, ?_⟩ <;> simp [Control]

  | succ n ih =>
    obtain ⟨Y, prior, steps⟩ := ih
      (fun t ht => hx t (Nat.le_succ_of_le ht))
      (fun t ht => step t (Nat.lt_succ_of_lt ht))
    obtain ⟨last, hlast, gap⟩ := common_step hk near
      (hx n (Nat.le_succ _)) (hx (n+1) le_rfl) (prior n le_rfl) (step n (Nat.lt_succ_self _))
    refine ⟨fun t => if t ≤ n then Y t else last, ?_, ?_⟩
    · intro t ht
      rcases Nat.eq_or_lt_of_le ht with eq | lt
      · subst t
        simpa only [pow_succ, ite_eq_right (Nat.not_succ_le_self n)] using hlast
      · simp only [ite_eq_left (Nat.le_of_lt_succ lt)]
        exact prior t (Nat.le_of_lt_succ lt)
    · intro t ht
      have le := Nat.le_of_lt_succ ht
      simp only [ite_eq_left le]
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst t
        simp only [ite_eq_right (Nat.not_succ_le_self n)]
        exact gap
      · simp only [ite_eq_left (Nat.succ_le_of_lt lt)]
        exact steps t lt

omit [Fintype ι] in
theorem Seen.relax (hs : Seen k a b x y) (hk : 0 < k) (hle : k ≤ D)
    (hy : Positive y) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Seen D a b x y := by
  obtain ⟨v, w, hv, hw, h⟩ := hs
  refine ⟨v, w, hv, hw, fun i => ?_⟩
  obtain ⟨⟨p, q⟩, ⟨r, s⟩⟩ := h i
  have P := pos_of_mul_pos_right ((mul_pos (ha i) (hy i).1).trans_le q) hk.le
  have Q := pos_of_mul_pos_right ((mul_pos (hb i) (hy i).2).trans_le s) hk.le

  exact ⟨⟨p, q.trans (mul_le_mul_of_nonneg_right hle P.le)⟩,
    ⟨r, s.trans (mul_le_mul_of_nonneg_right hle Q.le)⟩⟩

/-- If the odds of prior versus incoming composition are
within a factor K² in every gap, a common retention model is feasible
after multiplying the error factor by K once per gap. -/
theorem OddsFits.common (fit : OddsFits n k a b m L) (hk : 1 ≤ K)
    (near : L ≤ K^2) (allow : k * K^n ≤ D) :
    Fits n D a b m := by
  obtain ⟨one, ha, hb, X, read, step⟩ := fit
  obtain ⟨Y, prior, steps⟩ := common_run hk near (fun t ht => (read t ht).1) step
  have kp := zero_lt_one.trans_le hk
  have hp := zero_lt_one.trans_le one
  exact ⟨(one_le_mul_of_one_le_of_one_le one (one_le_pow₀ hk)).trans allow,
    ha, hb, Y, fun t ht => by
      obtain ⟨comp, _, _, P, Q⟩ := prior t ht
      have obs := P.seen Q (read t ht).2 ha hb
      exact ⟨comp, obs.relax (mul_pos hp (pow_pos kp _))
        ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk ht) hp.le).trans allow)
        comp.1 ha hb⟩, steps⟩

end
end LipidPanel
