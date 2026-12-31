module

public import Bridge.Recovery
public import Bridge.Demand
public import Bridge.Join

/-! As PL accumulates, rising PA throughput allows a smaller LPA
backlog. This bound uses a correction proportional to saturated LPA. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

def allowanceAt (x : X) (t : ℝ) := remaining t + fraction t * Ls x

variable {x : X} {t : ℝ} {i : Fin 4} {z : ℝ → X}

/-- On the upper branch the backlog bound implies both PA cost bounds. -/
theorem late_costs (h : Feasible x) (hb : ∀ i, levelQ x i ≤ 350)
    (hl : 2000 ≤ t) (hu : t ≤ 2740) (hh : ∀ i, levelQ x i ≤ allowanceAt x t) :
    lsCost x ≤ min 808 (lateS t) ∧ luCost x ≤ lateU t := by
  obtain ⟨hf,hf',hr,_⟩ := recovery_profile hl hu
  refine ⟨le_min (cost_350 h hb).1 (cost_s h ?_), cost_u h (σ := fraction t)
    (by linarith only [hr]) hf' hh⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (levelQ x) Finset.univ_nonempty
  have act : Active x i := fun j => hi j (Finset.mem_univ _)
  have he := hh i
  unfold allowanceAt at he
  intro j
  apply (act j).trans
  rw [le_div_iff₀ (by linarith only [hf'])]
  linarith only [he, mul_le_mul_of_nonneg_left (h.L_bounds act).2.2 hf]

theorem recovery_aux {b r f k v a w : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hf : 0 ≤ f) (hv : 0 < v) (hk : v ≤ k) (ha : b ≤ a) (hw : w ≤ r)
    (hh : k*(a-w) < f*a) : v*(b-r) < f*b := by
  rcases lt_or_ge b r with h | h
  · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hv (sub_neg.mpr h)) (mul_nonneg hf hb)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h))
  have hk' := hv.trans_le hk
  rcases le_total k f with he | he
  · linarith only [mul_pos hk' hr,mul_le_mul_of_nonneg_right he hb]
  · linarith only [hh,mul_le_mul_of_nonneg_left hw hk'.le,
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr he)]

theorem recovery_bound (h : Feasible x) (act : Active x i) (hq : levelQ x i < 350)
    (hl : 2000 ≤ t) (hu : t ≤ 2740) (hw : highW t ≤ stock x)
    (hc : levelQ x i = allowanceAt x t) :
    0 < -recovery t * ((warm x).B - (warm x).removal) +
      (0.00014415*((warm x).B - (warm x).removal)*Ls x +
       fraction t*(Bs x - Cs x)) - rateQ x i := by
  obtain ⟨hf,_,hr,hk,hb,hs,h₀,h₁⟩ := recovery_profile hl hu
  have hp := Ls_nonneg h.pos
  have hv : 0 < recovery t - 0.00014415*Ls x := by
    linarith only [hk,(h.L_bounds act).2.2,hq]
  have hw₀ : 0 < highW t := by
    by_contra! hneg
    have he := le_antisymm hneg h₀
    rw [he] at hs
    norm_num [slopeAt] at hs
    linarith only [hs,hf]
  have hw' : 0.0005999 * highW t ≤ (warm x).removal := by
    change _ ≤ growth * stock x
    unfold growth
    linarith only [hw,h₀]
  have hb₀ : 0 ≤ (warm x).B := mul_nonneg (feedback_nonnegative h.pos) h.physical.b
  have hr₀ := lt_of_lt_of_le (show 0 < 0.0005999 * highW t by positivity) hw'
  have he := recovery_aux hb₀ hr₀ hf hv (sub_le_self _ (by positivity)) (h.fast h₀ hw) hw' hb
  have ht : 0 ≤ through x := add_nonneg (Cs_nonneg h.pos)
    (mul_nonneg (feedback_nonnegative h.pos) (add_nonneg (h.pos _) (h.pos _)))
  have hq' : 95 ≤ levelQ x i := by
    rw [hc]
    exact hr.trans (le_add_of_nonneg_right (mul_nonneg hf hp))
  have hu' := ((slopeAt_ok _ h₀ (by linarith only [h₁])).rate h (feedback_le h₀ hw) act hq').trans
    (mul_le_mul_of_nonneg_right hs ht)
  have he' : (warm x).B = Bs x + Bu x := h.absent.B 0 0
  unfold through at hu'
  linarith only [he,hu',congrArg (fraction t * ·) he']

end Bridge
