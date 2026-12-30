import PeriodicFlow.CubicBudget
import PeriodicFlow.ExponentialBounds

/-! A lower bound for all subdivisions of the cubic comparison. Before
time s ≤ 1, each of the first two defect terms dominates its coefficient
times t² exp(-3s). Only the leading mode is needed in the growth rate. -/
noncomputable section
namespace PeriodicFlow
open Filter Topology
set_option maxRecDepth 8192

def cubicK (m n p t : ℝ) := tailCost m n p t (Real.exp (-t))

def cubicR (l d e t : ℝ) := tailLoss l d e t (Real.exp (-t))

/-- The budget and updated radius may be rounded up independently at each cut. -/
inductive CubicPartition (m n p l d e : ℝ) : ℝ → ℝ → Prop where
  | start {x : ℝ} (hx : 0 ≤ x) : CubicPartition m n p l d e 0 x
  | step {a b x y C D : ℝ} (prev : CubicPartition m n p l d e a x) (hab : a ≤ b)
      (cost : cubicK m n p a - cubicK m n p b ≤ C)
      (loss : cubicR l d e a - cubicR l d e b ≤ D)
      (advance : (x + D) * Real.exp C ≤ y) : CubicPartition m n p l d e b y

def CubicGuard (m L s v : ℝ) : Prop :=
  0 < s ∧ s ≤ 1 ∧ 0 ≤ v ∧ v ≤ (1-s/256)^256 ∧ 2 ≤ m*v ∧
  6 < L*v^3*s^3/3 * (1+(m^2/4*v^2)/256)^256

/-- This concerns the cubic scalar majorants, including their leading
term at a restart. No lower bound on an arbitrary signed trial is needed. -/
structure CubicMiss (m n p l d e : ℝ) : Prop where
  finite : ∀ t r, CubicPartition m n p l d e t r →
    6 < (r + cubicR l d e t) * Real.exp (cubicK m n p t)
  early : ∀ t r, CubicPartition m n p l d e t r → 2 ≤ r + m * Real.exp (-t)
  infinite : ∀ {T y : ℕ → ℝ} {z : ℝ}, (∀ i, CubicPartition m n p l d e (T i) (y i)) →
    Tendsto T atTop atTop → Tendsto y atTop (𝓝 z) → 6 ≤ z

private def firstK (m t : ℝ) := m^2/4 * Real.exp (-t)^2

private def paid (L v t : ℝ) := L*v^3*t^3/3

variable {m n p l d e L s v a b t r : ℝ}

private theorem firstK_step (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    firstK m a - firstK m b ≤ cubicK m n p a - cubicK m n p b := by
  have deriv (t : ℝ) : HasDerivAt (fun z => -firstK m z) ((m * Real.exp (-t))^2/2) t := by
    convert (((hasDerivAt_id' t).neg.exp.pow 2).const_mul (m^2/4)).neg using 1
    · rfl
    simp only [Pi.neg_apply, Nat.cast_ofNat]
    ring
  have cf : Continuous (fun t => (m * Real.exp (-t))^2/2) := by fun_prop
  have cg : Continuous (fun t => (m * Real.exp (-t) + n * (t * Real.exp (-2*t)) +
      p * (t^2 * Real.exp (-3*t)))^2 / 2) := by fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (cf.intervalIntegrable a b)
  rw [neg_sub_neg] at eq
  rw [← eq]
  refine le_trans ?_ (cubic_cost_budget hm hn hp ha hab le_rfl (Real.exp_pos _).le le_rfl)
  refine intervalIntegral.integral_mono_on hab (cf.intervalIntegrable _ _)
    (cg.intervalIntegrable _ _) fun t ht => ?_
  have := ha.trans ht.1
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)) 2)
    (by norm_num)

private theorem paid_step (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e)
    (floor : L ≤ l+d) (cap : s ≤ 1) (hv : 0 ≤ v) (low : v ≤ Real.exp (-s))
    (ha : 0 ≤ a) (hab : a ≤ b) (hbs : b ≤ s) :
    paid L v b - paid L v a ≤ cubicR l d e a - cubicR l d e b := by
  have deriv (t : ℝ) : HasDerivAt (paid L v) (L*v^3*t^2) t := by
    convert (((hasDerivAt_id' t).pow 3).const_mul (L*v^3)).div_const 3 using 1
    · rfl
    simp only [Nat.cast_ofNat]
    ring
  have cf : Continuous (fun t => L*v^3*t^2) := by fun_prop
  have cg : Continuous (fun t => t * Real.exp (-3*t) * l + t^2 * Real.exp (-3*t) * d +
      t^2 * Real.exp (-4*t) * e) := by fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (cf.intervalIntegrable a b)
  rw [← eq]
  refine le_trans ?_ (cubic_loss_budget hl hd he ha hab le_rfl (Real.exp_pos _).le le_rfl)
  refine intervalIntegral.integral_mono_on hab (cf.intervalIntegrable _ _)
    (cg.intervalIntegrable _ _) fun t ht => ?_
  have ht₀ := ha.trans ht.1
  have hts := ht.2.trans hbs
  have decay : v^3 ≤ Real.exp (-3*t) := by
    have eq : Real.exp (-3*t) = Real.exp (-t)^3 := by
      simpa only [Nat.cast_ofNat, mul_neg, neg_mul] using Real.exp_nat_mul (-t) 3
    rw [eq]
    exact pow_le_pow_left₀ hv (low.trans (Real.exp_le_exp.mpr (neg_le_neg hts))) 3
  have quad : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht₀ (hts.trans cap)
  calc
    _ ≤ (l+d)*Real.exp (-3*t)*t^2 := by gcongr
    _ = t^2 * Real.exp (-3*t) * l + t^2 * Real.exp (-3*t) * d := by ring
    _ ≤ _ := by
      apply le_add_of_le_of_nonneg _ (by positivity)
      gcongr

private theorem firstK_decreasing (hab : a ≤ b) : firstK m b ≤ firstK m a := by
  unfold firstK
  gcongr

private theorem cubic_prefix (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e) (floor : L ≤ l+d)
    (hs : 0 ≤ s) (cap : s ≤ 1) (hv : 0 ≤ v) (low : v ≤ Real.exp (-s))
    (path : CubicPartition m n p l d e t r) :
    0 ≤ t ∧ 0 ≤ r ∧ paid L v (min t s) * Real.exp (firstK m s)
      ≤ r * Real.exp (firstK m t) := by
  have decreasing {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      cubicR l d e b ≤ cubicR l d e a := by
    apply sub_nonneg.mp
    refine le_trans ?_ (cubic_loss_budget hl hd he ha hab le_rfl (Real.exp_pos _).le le_rfl)
    exact intervalIntegral.integral_nonneg hab (fun _ ht => by have := ha.trans ht.1; positivity)
  induction path with
  | start hx =>
    simp only [min_eq_left hs, paid, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div, zero_mul]
    exact ⟨le_rfl, hx, by positivity⟩
  | @step a b x y C D _ hab cost loss advance ih =>
    obtain ⟨ha, hx, prior⟩ := ih
    have hD := (sub_nonneg.mpr (decreasing ha hab)).trans loss
    have step : (paid L v (min b s) - paid L v (min a s)) * Real.exp (firstK m s)
        ≤ D * Real.exp (firstK m a) := by
      rcases le_total a s with has | hsa
      · rw [min_eq_left has]
        have hmin := le_min hab has
        have part := paid_step hl hd he floor cap hv low ha hmin (min_le_right b s)
        exact mul_le_mul (part.trans ((sub_le_sub_left
          (decreasing (ha.trans hmin) (min_le_left b s)) _).trans loss))
          (Real.exp_le_exp.mpr (firstK_decreasing has)) (Real.exp_pos _).le hD
      rw [min_eq_right hsa, min_eq_right (hsa.trans hab), sub_self, zero_mul]
      positivity
    refine ⟨ha.trans hab, le_trans (by positivity) advance, ?_⟩
    have cost' := (firstK_step hm hn hp ha hab).trans cost
    calc
      _ = paid L v (min a s) * Real.exp (firstK m s) +
          (paid L v (min b s) - paid L v (min a s)) * Real.exp (firstK m s) := by ring
      _ ≤ (x+D) * Real.exp (firstK m a) := by rw [add_mul]; exact add_le_add prior step
      _ ≤ (x+D) * Real.exp (C + firstK m b) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_iff_le_add.mp cost'))
          (add_nonneg hx hD)
      _ ≤ _ := by
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right advance (Real.exp_pos _).le

private theorem exp_firstK {x : ℝ} (hx : x ≤ 1) : Real.exp x < 3 := by
  refine (Real.exp_le_exp.mpr hx).trans_lt ?_
  have h := support_exp_lower (c := -1) 8 (by decide) (by norm_num)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  norm_num at h
  linarith only [h]

/-- The comparison uses only a lower bound for the sum l + d, leaving
the division of the defect between these two terms unrestricted. -/
theorem cubic_miss_exp (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e) (floor : L ≤ l+d)
    (hs : 0 ≤ s) (cap : s ≤ 1) (hv : 0 ≤ v) (low : v ≤ Real.exp (-s))
    (edge : 2 ≤ m*v) (gap : 6 < L*v^3*s^3/3 * Real.exp (m^2/4*Real.exp (-s)^2)) :
    CubicMiss m n p l d e := by
  have big : 6 < paid L v s * Real.exp (firstK m s) := gap
  refine ⟨?_, ?_, ?_⟩
  · intro t r path
    obtain ⟨ht, hr, prior⟩ := cubic_prefix hm hn hp hl hd he floor hs cap hv low path
    have residual : 0 ≤ cubicR l d e t := by unfold cubicR tailLoss; positivity
    have k : firstK m t ≤ cubicK m n p t := by
      unfold firstK cubicK tailCost
      repeat first | apply le_add_of_le_of_nonneg _ (by positivity) | exact le_rfl
    refine big.trans_le (le_trans ?_
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr k) (add_nonneg hr residual)))
    rcases le_total s t with hst | hts
    · rw [min_eq_right hst] at prior
      exact prior.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right residual)
        (Real.exp_pos _).le)
    rw [min_eq_left hts] at prior
    have rem : 0 ≤ cubicR l d e s := by unfold cubicR tailLoss; positivity
    have part := (paid_step hl hd he floor cap hv low ht hts le_rfl).trans
      (sub_le_self _ rem)
    have later := mul_le_mul part (Real.exp_le_exp.mpr (firstK_decreasing (m := m) hts))
      (Real.exp_pos _).le residual
    rw [add_mul]
    linarith only [prior, later]
  · intro t r path
    obtain ⟨_, hr, prior⟩ := cubic_prefix hm hn hp hl hd he floor hs cap hv low path
    by_cases enough : 2 ≤ m * Real.exp (-t)
    · exact enough.trans (le_add_of_nonneg_left hr)
    have late : s ≤ t := by
      by_contra! h
      exact enough (edge.trans (mul_le_mul_of_nonneg_left
        (low.trans (Real.exp_le_exp.mpr (neg_le_neg h.le))) hm))
    rw [min_eq_right late] at prior
    have small : firstK m t ≤ 1 := by
      have sq := pow_le_pow_left₀ (by positivity : 0 ≤ m * Real.exp (-t)) (not_le.mp enough).le 2
      unfold firstK
      linarith only [sq]
    have last : 6 < r * 3 :=
      (big.trans_le prior).trans_le (mul_le_mul_of_nonneg_left (exp_firstK small).le hr)
    exact le_add_of_le_of_nonneg (by linarith only [last]) (by positivity)
  · intro T y z paths ht hy
    have hk : Tendsto (firstK m) atTop (𝓝 0) := by
      unfold firstK
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).const_mul (m^2/4)
    have bound : ∀ᶠ i in atTop, 6 ≤ y i * Real.exp (firstK m (T i)) := by
      filter_upwards [ht.eventually (eventually_ge_atTop s)] with i hi
      have paid_i := (cubic_prefix hm hn hp hl hd he floor hs cap hv low (paths i)).2.2
      rw [min_eq_right hi] at paid_i
      exact big.le.trans paid_i
    simpa using le_of_tendsto_of_tendsto tendsto_const_nhds
      (hy.mul (hk.comp ht).rexp) bound

theorem cubic_miss (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e) (hL : 0 ≤ L)
    (floor : L ≤ l+d) (test : CubicGuard m L s v) : CubicMiss m n p l d e := by
  obtain ⟨hs, cap, hv, bound, edge, gap⟩ := test
  have lower := support_exp_lower (c := -s) 256 (by decide) (by norm_num; linarith only [cap])
  norm_num only [Nat.cast_ofNat] at lower
  rw [neg_div, ← sub_eq_add_neg] at lower
  have low := bound.trans lower
  refine cubic_miss_exp hm hn hp hl hd he floor hs.le cap hv low edge ?_
  have grow := support_exp_lower (c := m^2/4*v^2) 256 (by decide) (by positivity)
  norm_num only [Nat.cast_ofNat] at grow
  exact gap.trans_le (mul_le_mul_of_nonneg_left
    (grow.trans (Real.exp_le_exp.mpr (by gcongr))) (by positivity))

private theorem restart_loss (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    l*(b^2*Real.exp (-3*b))/2 - l*(a^2*Real.exp (-3*a))/2 ≤
      cubicR l d e a - cubicR l d e b := by
  let f := fun t : ℝ => t * Real.exp (-3*t) * l - 3*l*t^2*Real.exp (-3*t)/2
  have deriv (t : ℝ) : HasDerivAt (fun z => l*(z^2*Real.exp (-3*z))/2) (f t) t := by
    have dt := hasDerivAt_id' t
    convert (((dt.pow 2).mul (dt.const_mul (-3)).exp).const_mul l).div_const 2 using 1
    unfold f
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous (fun t => t * Real.exp (-3*t) * l + t^2 * Real.exp (-3*t) * d +
      t^2 * Real.exp (-4*t) * e) := by fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (cf.intervalIntegrable a b)
  rw [← eq]
  refine le_trans ?_ (cubic_loss_budget hl hd he ha hab le_rfl (Real.exp_pos _).le le_rfl)
  refine intervalIntegral.integral_mono_on hab (cf.intervalIntegrable _ _)
    (cg.intervalIntegrable _ _) fun t _ => ?_
  unfold f
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (sub_le_self _ (by positivity)) (by positivity)) (by positivity)

private theorem restart_paid (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e) (path : CubicPartition m n p l d e t r) :
    0 ≤ t ∧ l*(t^2*Real.exp (-3*t))/2 ≤ r := by
  induction path with
  | start hx => simpa using And.intro (le_refl (0:ℝ)) hx
  | @step a b x y C D _ hab cost loss advance ih =>
    obtain ⟨ha, paid⟩ := ih
    have hC : 0 ≤ C := (sub_nonneg.mpr (firstK_decreasing hab)).trans
      ((firstK_step hm hn hp ha hab).trans cost)
    have inc := (restart_loss hl hd he ha hab).trans loss
    have endpt : l*(b^2*Real.exp (-3*b))/2 ≤ x+D := by linarith only [paid, inc]
    have pos : 0 ≤ x+D := le_trans (by positivity) endpt
    exact ⟨ha.trans hab, endpt.trans ((le_mul_of_one_le_right pos
      (Real.one_le_exp hC)).trans advance)⟩

private theorem restart_exp {x : ℝ} (hx : x ≤ 1089/1024) : Real.exp x < 3 := by
  refine (Real.exp_le_exp.mpr hx).trans_lt ?_
  have h := support_exp_lower (c := -(1089/1024)) 256 (by decide) (by norm_num)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  norm_num at h
  linarith only [h]

/-- The first defect term alone pays for the cubic coefficient mismatch.
If the radius is below two, the leading term still has a margin of 1/16. -/
theorem cubic_restart (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e) (hL : 0 ≤ L)
    (floor : L ≤ l+d) (test : CubicGuard m L s v) (edge : 33/16 ≤ m*v)
    {t r : ℝ} (path : CubicPartition m n p l d e t r) :
    0 ≤ t ∧ l*(t^2*Real.exp (-3*t))/2 ≤ r ∧ (2 ≤ r ∨ 33/16 ≤ m*Real.exp (-t)) := by
  obtain ⟨hs, cap, hv, bound, _, gap⟩ := test
  have lower := support_exp_lower (c := -s) 256 (by decide) (by norm_num; linarith only [cap])
  norm_num only [Nat.cast_ofNat] at lower
  rw [neg_div, ← sub_eq_add_neg] at lower
  have low := bound.trans lower
  obtain ⟨ht, hr, prior⟩ := cubic_prefix hm hn hp hl hd he floor hs.le cap hv low path
  refine ⟨ht, (restart_paid hm hn hp hl hd he path).2, ?_⟩
  by_cases enough : 33/16 ≤ m * Real.exp (-t)
  · exact Or.inr enough
  left
  have late : s ≤ t := by
    by_contra! h
    exact enough (edge.trans (mul_le_mul_of_nonneg_left
      (low.trans (Real.exp_le_exp.mpr (neg_le_neg h.le))) hm))
  rw [min_eq_right late] at prior
  have small : firstK m t ≤ 1089/1024 := by
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ m * Real.exp (-t)) (not_le.mp enough).le 2
    unfold firstK
    linarith only [sq]
  have grow := support_exp_lower (c := m^2/4*v^2) 256 (by decide) (by positivity)
  norm_num only [Nat.cast_ofNat] at grow
  have big : 6 < paid L v s * Real.exp (firstK m s) := by
    unfold paid firstK
    exact gap.trans_le (mul_le_mul_of_nonneg_left
      (grow.trans (Real.exp_le_exp.mpr (by gcongr))) (by positivity))
  have last : 6 < r * 3 :=
    (big.trans_le prior).trans_le (mul_le_mul_of_nonneg_left (restart_exp small).le hr)
  linarith only [last]

end PeriodicFlow
