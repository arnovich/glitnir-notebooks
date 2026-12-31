import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact

/-! How much power four lines can carry with all phases locked.

The equal grid carries two units. Changing any one line lowers the maximum, and a line of
capacity at least two lowers it to at most 1.9. -/

namespace Upgrade
open Real Set Filter Topology

/-- Line capacities in the order source–a, a–sink, source–b, b–sink. -/
abbrev Lines := Fin 4 → ℝ

/-- Phases in the order source, a, b, sink. -/
abbrev Phases := Fin 4 → ℝ

/-- Power arriving at each junction minus power leaving it. -/
noncomputable def surplusA (k : Lines) (θ : Phases) : ℝ := k 0 * sin (θ 0 - θ 1) - k 1 * sin (θ 1 - θ 3)
noncomputable def surplusB (k : Lines) (θ : Phases) : ℝ := k 2 * sin (θ 0 - θ 2) - k 3 * sin (θ 2 - θ 3)

/-- Power leaving the source. -/
noncomputable def sent (k : Lines) (θ : Phases) : ℝ := k 0 * sin (θ 0 - θ 1) + k 2 * sin (θ 0 - θ 2)

/-- The powers P that the grid can carry with all phases locked. -/
def carried (k : Lines) : Set ℝ :=
  {P | ∃ θ : Phases, surplusA k θ = 0 ∧ surplusB k θ = 0 ∧ sent k θ = P}

theorem balanced_best : IsGreatest (carried 1) 2 := by
  constructor
  · refine ⟨![π, π / 2, π / 2, 0], ?_, ?_, ?_⟩
    all_goals norm_num [surplusA, surplusB, sent, show π - π / 2 = π / 2 by ring]
  · rintro P ⟨θ, -, -, rfl⟩
    simp only [sent, Pi.one_apply, one_mul]
    linarith [sin_le_one (θ 0 - θ 1), sin_le_one (θ 0 - θ 2)]

/-- If u and v both have sine one and x + y = u + v, then sin y = 1 forces sin x = 1. -/
theorem quarter_turns {x y u v : ℝ} (h : x + y = u + v) (hu : sin u = 1) (hv : sin v = 1)
    (hy : sin y = 1) : sin x = 1 := by
  have cu : cos u = 0 := by nlinarith [sin_sq_add_cos_sq u, sq_nonneg (cos u)]
  have cy : cos y = 0 := by nlinarith [sin_sq_add_cos_sq y, sq_nonneg (cos y)]
  rw [show x = u + v - y by linarith, sin_sub, cos_add, hu, hv, hy, cu, cy]
  ring

/-- One route with capacities c and one against a route with capacities one:
the two together carry two only if c = 1. -/
theorem route_lt {c x y u v : ℝ} (h : x + y = u + v) (hc : c ≠ 1)
    (hr : c * sin x = sin y) (hs : sin u = sin v) : sin y + sin u < 2 := by
  by_contra hn
  have hy := sin_le_one y
  have hu := sin_le_one u
  have hy1 : sin y = 1 := by linarith
  have hu1 : sin u = 1 := by linarith
  have hx := quarter_turns h hu1 (hs ▸ hu1) hy1
  rw [hx, hy1, mul_one] at hr
  exact hc hr

/-- With capacity at least two, the loss is at least five percent. -/
theorem route_le {c x y u v : ℝ} (h : x + y = u + v) (hc : 2 ≤ c)
    (hr : c * sin x = sin y) (hs : sin u = sin v) : sin y + sin u ≤ 19 / 10 := by
  by_contra! hn
  have hy := sin_le_one y
  have hu := sin_le_one u
  set f := sin y
  set s := sin u
  have hx0 : 0 < sin x := by
    by_contra! hx; nlinarith
  have hx1 : 2 * sin x ≤ f := by nlinarith
  -- the cosine of the total angle on the balanced route
  have hcuv : cos (u + v) ≤ 1 - 2 * s ^ 2 := by
    have e : cos u ^ 2 = cos v ^ 2 := by
      have := sin_sq_add_cos_sq u
      have := sin_sq_add_cos_sq v
      rw [← hs] at this; linarith
    rw [cos_add, ← hs]
    nlinarith [sin_sq_add_cos_sq u, sq_nonneg (cos u - cos v), sq_nonneg (cos u + cos v)]
  rw [← h, cos_add] at hcuv
  have p := sin_sq_add_cos_sq x
  have q := sin_sq_add_cos_sq y
  change _ + cos x ^ 2 = 1 at p
  change f ^ 2 + cos y ^ 2 = 1 at q
  -- weigh the product of cosines
  have w : -(cos x * cos y) ≤ cos x ^ 2 / 10 + cos y ^ 2 * 5 / 2 := by
    nlinarith [sq_nonneg (cos x + 5 * cos y)]
  have e₁ : sin x * f - sin x ^ 2 / 10 ≤ 19 / 40 * f ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (by linarith : 0 ≤ f)]
  have e₂ : 2 * (19 / 10 - f) ^ 2 < 2 * s ^ 2 := by nlinarith
  nlinarith [sq_nonneg (f - 38 / 40)]

/-- Every locked state satisfies the balance of the two routes with one changed line. -/
theorem changed_lt {i : Fin 4} {c : ℝ} (hc : c ≠ 1) {P : ℝ}
    (h : P ∈ carried (Function.update 1 i c)) : P < 2 := by
  obtain ⟨θ, ha, hb, rfl⟩ := h
  fin_cases i <;>
    simp [surplusA, surplusB, sent, Function.update, sub_eq_zero] at ha hb ⊢
  · have := route_lt (x := θ 0 - θ 1) (y := θ 1 - θ 3) (u := θ 0 - θ 2) (v := θ 2 - θ 3)
      (by ring) hc ha hb
    linarith
  · have := route_lt (x := θ 1 - θ 3) (y := θ 0 - θ 1) (u := θ 0 - θ 2) (v := θ 2 - θ 3)
      (by ring) hc ha.symm hb
    linarith
  · have := route_lt (x := θ 0 - θ 2) (y := θ 2 - θ 3) (u := θ 0 - θ 1) (v := θ 1 - θ 3)
      (by ring) hc hb ha
    linarith
  · have := route_lt (x := θ 2 - θ 3) (y := θ 0 - θ 2) (u := θ 0 - θ 1) (v := θ 1 - θ 3)
      (by ring) hc hb.symm ha
    linarith

theorem doubled_le {i : Fin 4} {c : ℝ} (hc : 2 ≤ c) {P : ℝ}
    (h : P ∈ carried (Function.update 1 i c)) : P ≤ 19 / 10 := by
  obtain ⟨θ, ha, hb, rfl⟩ := h
  fin_cases i <;>
    simp [surplusA, surplusB, sent, Function.update, sub_eq_zero] at ha hb ⊢
  · have := route_le (x := θ 0 - θ 1) (y := θ 1 - θ 3) (u := θ 0 - θ 2) (v := θ 2 - θ 3)
      (by ring) hc ha hb
    linarith
  · have := route_le (x := θ 1 - θ 3) (y := θ 0 - θ 1) (u := θ 0 - θ 2) (v := θ 2 - θ 3)
      (by ring) hc ha.symm hb
    linarith
  · have := route_le (x := θ 0 - θ 2) (y := θ 2 - θ 3) (u := θ 0 - θ 1) (v := θ 1 - θ 3)
      (by ring) hc hb ha
    linarith
  · have := route_le (x := θ 2 - θ 3) (y := θ 0 - θ 2) (u := θ 0 - θ 1) (v := θ 1 - θ 3)
      (by ring) hc hb.symm ha
    linarith

theorem sin_toIco (x : ℝ) (y : ℝ) :
    sin (toIcoMod two_pi_pos 0 x - toIcoMod two_pi_pos 0 y) = sin (x - y) := by
  rw [toIcoMod, toIcoMod, show x - toIcoDiv two_pi_pos 0 x • (2 * π) -
    (y - toIcoDiv two_pi_pos 0 y • (2 * π)) = x - y -
      ((toIcoDiv two_pi_pos 0 x - toIcoDiv two_pi_pos 0 y : ℤ) : ℝ) * (2 * π) by
    push_cast; simp only [zsmul_eq_mul]; ring]
  exact sin_sub_int_mul_two_pi _ _

/-- The powers a grid can carry form a compact set, so the largest is attained. -/
theorem carried_compact (k : Lines) : IsCompact (carried k) := by
  let box : Set Phases := Icc 0 (fun _ => 2 * π)
  have hA : Continuous (surplusA k) := by unfold surplusA; fun_prop
  have hB : Continuous (surplusB k) := by unfold surplusB; fun_prop
  have hS : Continuous (sent k) := by unfold sent; fun_prop
  have hK : IsCompact (box ∩ {θ | surplusA k θ = 0 ∧ surplusB k θ = 0}) :=
    isCompact_Icc.inter_right ((isClosed_eq hA continuous_const).inter (isClosed_eq hB continuous_const))
  convert hK.image hS using 1
  ext P
  constructor
  · rintro ⟨θ, ha, hb, rfl⟩
    refine ⟨fun j => toIcoMod two_pi_pos 0 (θ j), ⟨⟨fun j => ?_, fun j => ?_⟩, ?_, ?_⟩, ?_⟩
    · exact (toIcoMod_mem_Ico two_pi_pos 0 (θ j)).1
    · have := (toIcoMod_mem_Ico two_pi_pos 0 (θ j)).2
      rw [zero_add] at this
      exact this.le
    · simpa only [surplusA, sin_toIco] using ha
    · simpa only [surplusB, sin_toIco] using hb
    · simp only [sent, sin_toIco]
  · rintro ⟨θ, ⟨-, ha, hb⟩, rfl⟩
    exact ⟨θ, ha, hb, rfl⟩

/-- Changing any one line lowers the largest power the grid can carry. -/
theorem changed_worse (i : Fin 4) {c : ℝ} (hc : c ≠ 1) :
    ∃ M < 2, IsGreatest (carried (Function.update 1 i c)) M := by
  have hn : (carried (Function.update 1 i c)).Nonempty :=
    ⟨0, 0, by simp [surplusA], by simp [surplusB], by simp [sent]⟩
  obtain ⟨M, hM⟩ := (carried_compact _).exists_isGreatest hn
  exact ⟨M, changed_lt hc hM.1, hM⟩

end Upgrade
