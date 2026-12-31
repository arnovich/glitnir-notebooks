import Mathlib.Analysis.Complex.ExponentialBounds
import Readout.Binding
import Readout.Crossing
import Readout.Sampling

/-! # Inference after the load is known to be present

A finite set of samples covers a window when every query lies between
two sample times at most gap apart. Calibration is explicit. No statistical
model or interpolation rule for the noise is assumed.
-/

namespace Readout
open Set SAIF Real

/-- A finite record, with separate bounds on measurement error and
on the deviation of the measured signal from the nominated reference. -/
structure Record (X : ℝ → State) (a b target width noise gap : ℝ) : Prop where
  observed : ∃ S : Finset ℝ, ∃ m : ℝ → ℝ,
    (∀ t ∈ S, |total X t - m t| ≤ noise ∧ |m t - target| ≤ width) ∧
    ∀ t ∈ Icc a b, ∃ l ∈ S, ∃ r ∈ S, a ≤ l ∧ l ≤ t ∧ t ≤ r ∧ r ≤ b ∧ r-l ≤ gap

/-- The measured band widens by noise and a quadratic allowance for the gaps. -/
theorem Record.envelope {X : ℝ → State} {τ a b target width noise gap : ℝ}
    (obs : Record X a b target width noise gap)
    (ht : τ ∈ Icc (0 : ℝ) 100) (h : ResourceBounds τ X) (ha : τ ≤ a) (hb : b ≤ 100) :
    ∀ t ∈ Icc a b, |total X t - target| ≤ width + noise + 5/4*gap^2 := by
  obtain ⟨S, m, valid, cover⟩ := obs.observed
  have bound (t : ℝ) (hst : t ∈ S) : |total X t - target| ≤ width + noise := by
    obtain ⟨err, dev⟩ := valid t hst
    exact (abs_sub_le (total X t) (m t) target).trans
      ((add_le_add err dev).trans (add_comm _ _).le)
  apply sample_envelope ht h ha hb
  intro t ht'
  obtain ⟨l, hl, r, hr, al, lt, tr, rb, lg⟩ := cover t ht'
  exact ⟨l, r, al, lt, tr, rb, lg, bound l hl, bound r hr⟩

/-- The loaded phase satisfies the scalar binding model. -/
theorem loaded_binding {τ a b : ℝ} {X : ℝ → State} (h : ResourceBounds τ X)
    (ha : τ ≤ a) (hb : b ≤ 100) :
    Binding 1 (6/5) a b (total X) (fun s => X s 4) (fun _ => 2) := by
  have sub : Icc a b ⊆ Icc τ (100 : ℝ) := Icc_subset_Icc ha hb
  refine ⟨fun t ht => le_add_of_nonneg_left (h.after t (sub ht) 1).1,
    fun t ht => (h.after t (sub ht) 4).2, fun t ht => (h.after t (sub ht) 4).1, ?_⟩
  intro t ht
  rw [show 1 * ((total X t - X t 4) * (2 - X t 4)) - 6/5 * X t 4 = field 2 (X t) 4 by
    simp [total, field, flux]; ring]
  exact hasDerivWithinAt_pi.mp ((h.run.right t (sub ht)).mono sub) 4

/-- A constant reference free level P has occupied level C when
P(2−C) = 1.2 C. Only the binding equation needs to balance. -/
private theorem balanced {a b P C : ℝ}
    (hp : 0 ≤ P) (hc : C ∈ Icc (0 : ℝ) 2) (eq : P*(2-C) = 6/5*C) :
    Binding 1 (6/5) a b (fun _ => P+C) (fun _ => C) (fun _ => 2) := by
  refine ⟨fun _ _ => le_add_of_nonneg_left hp, fun _ _ => hc.2, fun _ _ => hc.1, ?_⟩
  intro t _
  rw [add_sub_cancel_right, one_mul, eq, sub_self]
  exact hasDerivWithinAt_const t _ _

/-- Continuous free-level bound around any binding reference.
Use any residual B with 2 ε ≤ (P + 3.2) B, where ε is the total error.
A decay rate up to P + 1.7 is valid on the loaded phase. -/
theorem loaded_error {τ a b P C ε B D r : ℝ} {X : ℝ → State}
    (ht : τ ∈ Icc (0 : ℝ) 100) (h : ResourceBounds τ X)
    (ha : τ ≤ a) (hab : a ≤ b) (hb : b ≤ 100)
    (hp : 0 ≤ P) (hc : C ∈ Icc (0 : ℝ) 2) (eq : P*(2-C) = 6/5*C)
    (hd : C ≤ D) (hi : 3/2 - C ≤ D) (hr : r ∈ Icc (0 : ℝ) (P + 17/10))
    (hB : 0 ≤ B) (size : 2*ε ≤ (P + 16/5)*B)
    (totals : ∀ t ∈ Icc a b, |total X t - (P+C)| ≤ ε) :
    ∀ t ∈ Icc a b, |X t 1 - P| ≤ ε + B + D * exp (-r*(t-a)) := by
  have sub : Icc a b ⊆ Icc (0 : ℝ) 100 := Icc_subset_Icc (ht.1.trans ha) hb
  have atA := sub (left_mem_Icc.mpr hab)
  have init : |X a 4 - C| ≤ B + D :=
    abs_le.mpr ⟨by linarith [h.nonnegative a atA 4], by linarith [(h.material a atA).2.1]⟩
  have cmp := occupancy_error (loaded_binding h ha hb) (balanced hp hc eq)
    (hc.1.trans hd) hr.1 init (by
      intro t hmem
      linarith [(h.material t (sub hmem)).2.1, hr.2]) (by
      intro t hmem
      have lo := h.nonnegative t (sub hmem) 4
      have up := (h.material t (sub hmem)).2.1
      have vac : 0 ≤ 2 - X t 4 := by linarith
      rw [sub_self, mul_zero, add_zero, one_mul, abs_mul, abs_of_nonneg vac, one_mul]
      refine (mul_le_mul_of_nonneg_left (totals t hmem) vac).trans ?_
      rcases le_total ε B with small | big
      · linarith only [mul_le_mul_of_nonneg_left small vac, mul_nonneg hp hB, hB]
      · linarith only [size, mul_nonneg lo (sub_nonneg.mpr big)])
  intro t hmem
  obtain ⟨l₁, u₁⟩ := abs_le.mp (cmp t hmem)
  obtain ⟨l₂, u₂⟩ := abs_le.mp (totals t hmem)
  unfold total at l₂ u₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A numeric upper bound on the residual from the unobserved initial state. -/
private theorem residual {d : ℝ} (hd : 2 ≤ d) :
    5/4 * exp (-(18/5)*d) ≤ 1/500 := by
  have large : 625 ≤ exp (18/5*d) := by
    calc
      (625 : ℝ) ≤ (2.7:ℝ)^7 := by norm_num
      _ ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp ((7:ℕ) * (1:ℝ)) := (exp_nat_mul _ _).symm
      _ ≤ exp (18/5*d) := exp_le_exp.mpr (by norm_num; linarith)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)

/-- A finite set of measurements suffices for continuous 7.5% tracking
after two units in the observation window. The reference total is
1.9 + 38/31. Neither initial occupancy nor prior tracking is measured. -/
theorem sampled_recovery {τ a b : ℝ} {X : ℝ → State}
    (ht : τ ∈ Icc (0 : ℝ) 100) (h : ResourceBounds τ X)
    (ha : τ ≤ a) (hb : b ≤ 100)
    (obs : Record X a b (969/310) (1/100) (1/100) (1/10)) :
    ∀ t ∈ Icc (a+2) b, |X t 1 - 2| ≤ 3/20 := by
  intro t hmem
  have inside : t ∈ Icc a b := ⟨by linarith [hmem.1], hmem.2⟩
  have totalBand := obs.envelope ht h ha hb
  have bound := loaded_error (P := 19/10) (C := 38/31) (ε := 13/400) (B := 13/1000)
    (D := 5/4) (r := 18/5) ht h ha (inside.1.trans inside.2) hb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro s hs
      convert totalBand s hs using 2 <;> norm_num) t inside
  obtain ⟨low, high⟩ := abs_le.mp bound
  have tail := residual (by linarith [hmem.1] : 2 ≤ t-a)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The very same total, within 0.002 of two forever, can be a free
signal with no sites or can hide a free level of 1.06. This is a pair
of binding histories only. The five-state equations are not imposed. -/
theorem equal_totals (a b : ℝ) :
    ∃ q c C : ℝ → ℝ, Binding 1 (6/5) a b q c (fun _ => 0) ∧
      Binding 1 (6/5) a b q C (fun _ => 2) ∧
      ∀ t : ℝ, |q t - 2| ≤ 1/500 ∧ |q t - c t - 2| ≤ 1/500 ∧ q t - C t = 53/50 := by
  refine ⟨fun _ => 53/50 + 106/113, fun _ => 0, fun _ => 106/113,
    ⟨fun _ _ => by norm_num, fun _ _ => le_rfl, fun _ _ => le_rfl, ?_⟩,
    balanced (by norm_num) (by norm_num) (by norm_num), fun _ => by norm_num⟩
  intro t _
  norm_num
  exact hasDerivWithinAt_const t _ _

/-- For any capacity and total with known lower bounds, association
dominates loss below a proposed occupancy C. A lower rate k₀ maintained
there gives a deadline even with no initial occupancy information. -/
theorem occupancy_floor {k μ a b Q M C k₀ s : ℝ} {q c L : ℝ → ℝ}
    (h : Binding k μ a b q c L) (hk : 0 ≤ k) (hm : 0 ≤ μ)
    (level : C ≤ Q) (room : C ≤ M)
    (total_min : ∀ t ∈ Icc a b, Q ≤ q t)
    (sites_min : ∀ t ∈ Icc a b, M ≤ L t)
    (slope : k₀ ∈ Icc (0 : ℝ) (k*((Q-C)*(M-C)) - μ*C))
    (lag : 0 ≤ s) (enough : C ≤ k₀*s) :
    ∀ t ∈ Icc (a+s) b, C ≤ c t := by
  intro t ht
  have ab : a ≤ b := by linarith [ht.1, ht.2]
  refine rise (a := a) (le_add_of_nonneg_right lag) (ht.1.trans ht.2) slope.1
    (by linarith [h.nonneg a (left_mem_Icc.mpr ab)]) h.diff ?_ t ht
  intro u hu small
  have y : Q-C ≤ q u - c u := sub_le_sub (total_min u hu) small.le
  have v : M-C ≤ L u - c u := sub_le_sub (sites_min u hu) small.le
  have bind := mul_le_mul y v (sub_nonneg.mpr room) ((sub_nonneg.mpr level).trans y)
  exact slope.2.trans (sub_le_sub (mul_le_mul_of_nonneg_left bind hk)
    (mul_le_mul_of_nonneg_left small.le hm))

/-- If a total stays near the unloaded target while capacity is near
two, then the free level must be below the 10% tracking band. -/
theorem reject_unloaded_total {a b : ℝ} {q c L : ℝ → ℝ}
    (h : Binding 1 (6/5) a b q c L)
    (totals : ∀ t ∈ Icc a b, |q t - 2| ≤ 1/20)
    (sites : ∀ t ∈ Icc a b, |L t - 2| ≤ 1/10) :
    ∀ t ∈ Icc (a+3/20) b, q t - c t ≤ 7/4 := by
  intro t ht
  have floor := occupancy_floor (Q := 39/20) (M := 19/10) (C := 3/10)
    (k₀ := 2) (s := 3/20) h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u hu => by linarith [(abs_le.mp (totals u hu)).1])
    (fun u hu => by linarith [(abs_le.mp (sites u hu)).1])
    (by norm_num) (by norm_num) (by norm_num) t ht
  have here : t ∈ Icc a b := ⟨by linarith [ht.1], ht.2⟩
  linarith [(abs_le.mp (totals t here)).2]

end Readout
