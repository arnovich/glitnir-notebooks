import PeriodicFlow.CubicBudget

/-! A fixed amount of the two-term trial's defect must be paid before any
chosen cutoff. Subdividing time cannot move this charge past the cutoff. -/
noncomputable section
namespace PeriodicFlow
open Filter Topology

def drivenK (m n t : ℝ) := tailCost m n 0 t (Real.exp (-t))

def drivenR (l t : ℝ) := tailLoss l 0 0 t (Real.exp (-t))

/-- The same two-term global estimate on any ordered list of cuts. Budgets may
overestimate the exact differences of tails and steps may round up. -/
inductive DrivenPartition (m n l : ℝ) : ℝ → ℝ → Prop where
  | start {x : ℝ} (hx : 0 ≤ x) : DrivenPartition m n l 0 x
  | step {a b x y C D : ℝ} (prev : DrivenPartition m n l a x) (hab : a ≤ b)
      (cost : drivenK m n a - drivenK m n b ≤ C)
      (loss : drivenR l a - drivenR l b ≤ D)
      (advance : (x + D) * Real.exp C ≤ y) : DrivenPartition m n l b y

/-- A common lower bound strictly above one, including arbitrarily fine cuts. -/
def DrivenMiss (m n l : ℝ) : Prop :=
  ∃ B : ℝ, 1 < B ∧ ∀ t r, DrivenPartition m n l t r →
    B ≤ (r + drivenR l t) * Real.exp (drivenK m n t)

variable {m n l a b s t r : ℝ}

private theorem decreasing_cost (hm : 0 ≤ m) (hn : 0 ≤ n) (ha : 0 ≤ a) (hab : a ≤ b) :
    drivenK m n b ≤ drivenK m n a := by
  apply sub_nonneg.mp
  refine le_trans ?_ (cubic_cost_budget hm hn le_rfl ha hab le_rfl (Real.exp_pos _).le le_rfl)
  exact intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)

private theorem decreasing_loss (hl : 0 ≤ l) (ha : 0 ≤ a) (hab : a ≤ b) :
    drivenR l b ≤ drivenR l a := by
  apply sub_nonneg.mp
  refine le_trans ?_ (cubic_loss_budget hl le_rfl le_rfl ha hab le_rfl (Real.exp_pos _).le le_rfl)
  exact intervalIntegral.integral_nonneg hab (fun _ ht => by have := ha.trans ht.1; positivity)

/-- Each step pays for the part of its interval lying before the cutoff.
The minimum handles an interval straddling the cutoff without inserting a cut. -/
theorem before_cut (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ l) (hs : 0 ≤ s)
    (path : DrivenPartition m n l t r) :
    0 ≤ t ∧ 0 ≤ r ∧ (drivenR l 0 - drivenR l (min t s)) * Real.exp (drivenK m n s)
      ≤ r * Real.exp (drivenK m n t) := by
  induction path with
  | start hx => simp only [min_eq_left hs, sub_self, zero_mul]; exact ⟨le_rfl, hx, by positivity⟩
  | @step a b x y C D _ hab cost loss advance ih =>
    obtain ⟨ha, hx, prior⟩ := ih
    have hd := (sub_nonneg.mpr (decreasing_loss hl ha hab)).trans loss
    have paid : (drivenR l (min a s) - drivenR l (min b s)) * Real.exp (drivenK m n s)
        ≤ D * Real.exp (drivenK m n a) := by
      rcases le_total a s with has | hsa
      · rw [min_eq_left has]
        have hmin := le_min hab has
        exact mul_le_mul
          ((sub_le_sub_left (decreasing_loss hl (ha.trans hmin) (min_le_left b s)) _).trans loss)
          (Real.exp_le_exp.mpr (decreasing_cost hm hn ha has)) (Real.exp_pos _).le hd
      rw [min_eq_right hsa, min_eq_right (hsa.trans hab), sub_self, zero_mul]
      positivity
    refine ⟨ha.trans hab, le_trans (by positivity) advance, ?_⟩
    calc
      _ = (drivenR l 0 - drivenR l (min a s)) * Real.exp (drivenK m n s) +
          (drivenR l (min a s) - drivenR l (min b s)) * Real.exp (drivenK m n s) := by ring
      _ ≤ (x+D) * Real.exp (drivenK m n a) := by rw [add_mul]; exact add_le_add prior paid
      _ ≤ (x+D) * Real.exp (C + drivenK m n b) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_iff_le_add.mp cost))
          (add_nonneg hx hd)
      _ ≤ _ := by
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right advance (Real.exp_pos _).le

theorem DrivenPartition.lower (path : DrivenPartition m n l t r)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ l) (hs : 0 ≤ s) :
    (drivenR l 0 - drivenR l s) * Real.exp (drivenK m n s) ≤
      (r + drivenR l t) * Real.exp (drivenK m n t) := by
  obtain ⟨ht, _, prior⟩ := before_cut hm hn hl hs path
  have residual : 0 ≤ drivenR l t := by unfold drivenR tailLoss; positivity
  rcases le_total s t with hst | hts
  · rw [min_eq_right hst] at prior
    exact prior.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right residual)
      (Real.exp_pos _).le)
  rw [min_eq_left hts] at prior
  have rem : 0 ≤ drivenR l s := by unfold drivenR tailLoss; positivity
  have later := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (decreasing_cost hm hn ht hts)) residual
  rw [add_mul]
  linarith only [prior, later, mul_nonneg rem (Real.exp_pos (drivenK m n s)).le]

theorem DrivenMiss.finite (miss : DrivenMiss m n l) (path : DrivenPartition m n l t r) :
    1 < (r + drivenR l t) * Real.exp (drivenK m n t) := by
  obtain ⟨_, gap, all⟩ := miss
  exact gap.trans_le (all t r path)

private theorem driven_tails (m n l : ℝ) :
    Tendsto (drivenK m n) atTop (𝓝 0) ∧ Tendsto (drivenR l) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hte : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  let K := fun z : ℝ × ℝ => m^2/4*z.1^2 + m*n/9*((z.1+3*z.2)*z.1^2) +
    (n^2/2)/32*((z.1^2+4*z.2*z.1+8*z.2^2)*z.1^2)
  let R := fun z : ℝ × ℝ => l/9*((z.1+3*z.2)*z.1^2)
  have hk : Continuous K := by unfold K; fun_prop
  have hr : Continuous R := by unfold R; fun_prop
  have eqk : drivenK m n = fun t => K (Real.exp (-t), t * Real.exp (-t)) := by
    funext t
    unfold K drivenK tailCost
    dsimp
    ring
  have eqr : drivenR l = fun t => R (Real.exp (-t), t * Real.exp (-t)) := by
    funext t
    unfold R drivenR tailLoss
    dsimp
    ring
  rw [eqk, eqr]
  have h := he.prodMk_nhds hte
  simpa [Function.comp_def, K, R] using
    And.intro ((hk.tendsto (0,0)).comp h) ((hr.tendsto (0,0)).comp h)

/-- The prefix paths need not even be nested. This covers any countable
partition tending to infinity and convergent refinements of unrelated prefixes. -/
theorem DrivenMiss.infinite (miss : DrivenMiss m n l) {T y : ℕ → ℝ} {z : ℝ}
    (paths : ∀ i, DrivenPartition m n l (T i) (y i)) (ht : Tendsto T atTop atTop)
    (hy : Tendsto y atTop (𝓝 z)) : 1 < z := by
  obtain ⟨_, gap, all⟩ := miss
  obtain ⟨hk, hr⟩ := driven_tails m n l
  have bound := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hy.add (hr.comp ht)).mul (hk.comp ht).rexp) (Eventually.of_forall (fun i => all _ _ (paths i)))
  exact gap.trans_le (by simpa using bound)

end PeriodicFlow
