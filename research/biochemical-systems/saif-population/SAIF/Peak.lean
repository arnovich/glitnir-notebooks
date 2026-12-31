import SAIF.Lag

/-! # A peak bound from linear inequalities

Write $q=y+c$ for the sum of free and bound output. The binding rate
cancels in $q'$. We bound $x+m q$ for a sequence of increasing slopes
$m$. Each preceding inequality controls the sign of the derivative
when the next inequality would be violated.
-/

namespace SAIF
open Set

private theorem supply_pre {p : State} (hp : physical 0 p)
    (lag : p 1 - 56 * p 3 ≤ 2 / 25) : control p ≤ 319/100 - 7/25 * p 1 := by
  have y : p 1 ≤ 317/100 :=
    (show p 1 ≤ alpha + 0 from (hp 1).2).trans (by norm_num [alpha])
  by_cases small : p 1 ≤ 2/25
  · have := (control_range (hp 3).1).2
    unfold alpha at this
    linarith
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg kappa_pos (hp 3).1)).mpr
  have low := mul_le_mul_of_nonneg_left lag
    (show 0 ≤ 319/100 - 7/25 * p 1 by linarith)
  have arc := mul_nonneg (sub_nonneg.mpr (le_of_not_ge small)) (sub_nonneg.mpr y)
  unfold alpha kappa
  linarith

private theorem supply_post {p : State} (hp : physical 2 p) (hb : bounded p)
    (lag : p 1 - 65 * p 3 ≤ 2 / 25) : control p ≤ 319/100 - 9/40 * p 1 := by
  have y : p 1 ≤ 22/5 := by linarith [hb.1, (hp 4).1]
  by_cases small : p 1 ≤ 2/25
  · have := (control_range (hp 3).1).2
    unfold alpha at this
    linarith
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg kappa_pos (hp 3).1)).mpr
  have low := mul_le_mul_of_nonneg_left lag
    (show 0 ≤ 319/100 - 9/40 * p 1 by linarith)
  have arc := mul_nonneg (sub_nonneg.mpr (le_of_not_ge small)) (sub_nonneg.mpr y)
  unfold alpha kappa
  linarith

private def face (X : ℝ → State) (a b m B : ℝ) : Prop :=
  ∀ t ∈ Icc a b, X t 0 + m * (X t 1 + X t 4) ≤ B

private structure Phase (X : ℝ → State) (L a b β C Q : ℝ) : Prop where
  sol : solves L a b X
  physical_at : ∀ t ∈ Icc a b, physical L (X t)
  supply : ∀ t ∈ Icc a b, control (X t) ≤ 319/100 - β * X t 1
  occupied : ∀ t ∈ Icc a b, X t 4 ≤ C
  initial : X a 0 ≤ 3162/1000 ∧ X a 1 + X a 4 ≤ Q

private theorem Phase.first {X : ℝ → State} {L a b β C Q : ℝ} (h : Phase X L a b β C Q) :
    face X a b 0 (3162/1000) := by
  intro t ht
  rw [zero_mul, add_zero]
  exact (show X t 0 ≤ alpha from (h.physical_at t ht 0).2).trans (by norm_num [alpha])

/-- Multiply the old and new inequalities by $M^2+β$ and $M+m(M-1)+β$
respectively. Their difference bounds $(M-m)(x+Mq)'$. -/
private theorem Phase.step {X : ℝ → State} {L a b β C Q m B : ℝ}
    (h : Phase X L a b β C Q) (prev : face X a b m B) (M D : ℝ)
    (check : m < M ∧ 0 ≤ M ∧ 0 ≤ M^2 + β ∧ 0 ≤ M + m*(M-1) + β ∧
      0 ≤ β + 4/5*M ∧ 3162/1000 + M*Q ≤ D ∧
      (M-m) * (319/100 + (β + 4/5*M)*C) + (M^2 + β)*B ≤ (M + m*(M-1) + β)*D) :
    face X a b M D := by
  obtain ⟨step, pos, old, new, weight, start, margin⟩ := check
  apply ceiling (f := fun t => X t 0 + M * (X t 1 + X t 4))
    (d := fun t => field L (X t) 0 + M * (field L (X t) 1 + field L (X t) 4))
  · exact (add_le_add h.initial.1 (mul_le_mul_of_nonneg_left h.initial.2 pos)).trans start
  · intro t ht
    have d := hasDerivWithinAt_pi.mp (h.sol t ht)
    exact (d 0).add (((d 1).add (d 4)).const_mul M)
  · intro t ht excess
    change control (X t) - X t 0 +
      M * (X t 0 - X t 1 - flux L (X t) + (flux L (X t) - X t 4 / 5)) ≤ 0
    apply le_of_mul_le_mul_left _ (sub_pos.mpr step)
    linarith only [margin, mul_le_mul_of_nonneg_left (prev t ht) old,
      mul_le_mul_of_nonneg_left excess.le new,
      mul_le_mul_of_nonneg_left (h.supply t ht) (sub_nonneg.mpr step.le),
      mul_le_mul_of_nonneg_left (h.occupied t ht) (mul_nonneg (sub_nonneg.mpr step.le) weight)]

private theorem pre_faces {X : ℝ → State} {τ : ℝ} (h : Phase X 0 0 τ (7/25) 0 0) :
    face X 0 τ 3 (52/5) := by
  have h₁ := h.step h.first (1/10) (3253/1000) (by norm_num)
  have h₂ := h.step h₁ (2/10) (34/10) (by norm_num)
  have h₃ := h.step h₂ (3/10) (3585/1000) (by norm_num)
  have h₄ := h.step h₃ (4/10) (3793/1000) (by norm_num)
  have h₅ := h.step h₄ (5/10) (4017/1000) (by norm_num)
  have h₆ := h.step h₅ (7/10) (4496/1000) (by norm_num)
  have h₇ := h.step h₆ 1 (5244/1000) (by norm_num)
  have h₈ := h.step h₇ (3/2) (6519/1000) (by norm_num)
  exact h.step h₈ 3 (52/5) (by norm_num)

private theorem post_faces {X : ℝ → State} {τ : ℝ}
    (h : Phase X 2 τ 100 (9/40) (3/2) (13/5)) :
    face X τ 100 (18/5) (429/25) := by
  have h₁ := h.step h.first (1/5) (375/100) (by norm_num)
  have h₂ := h.step h₁ (1/2) (484/100) (by norm_num)
  have h₃ := h.step h₂ 1 (677/100) (by norm_num)
  have h₄ := h.step h₃ 2 (1071/100) (by norm_num)
  exact h.step h₄ (18/5) (429/25) (by norm_num)

/-- The free output never exceeds 2.6, even if the switch is at an endpoint. -/
theorem peak {τ : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (0 : ℝ) 100) (run : Run τ X)
    (p₀ : ∀ t ∈ Icc (0 : ℝ) τ, physical 0 (X t))
    (p₂ : ∀ t ∈ Icc τ (100 : ℝ), physical 2 (X t))
    (hb : ∀ t ∈ Icc (0 : ℝ) 100, bounded (X t))
    (hpool : ∀ t ∈ Icc (0 : ℝ) 100, pool (X t)) :
    ∀ t ∈ Icc (0 : ℝ) 100, X t 1 ≤ 13/5 := by
  have left : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 100 := Icc_subset_Icc le_rfl hτ.2
  have right : Icc τ (100 : ℝ) ⊆ Icc (0 : ℝ) 100 := Icc_subset_Icc hτ.1 le_rfl
  have join : τ ∈ Icc (0 : ℝ) τ := ⟨hτ.1, le_rfl⟩
  have empty (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) : X t 4 = 0 :=
    le_antisymm (p₀ t ht 4).2 (p₀ t ht 4).1
  have lag₀ := lag_pre run.left p₀ (fun t ht => hpool t (left ht)) run.start
  have first : Phase X 0 0 τ (7/25) 0 0 :=
    ⟨run.left, p₀, fun t ht => supply_pre (p₀ t ht) (lag₀ t ht),
      fun t ht => (empty t ht).le, by norm_num [run.start]⟩
  have pre : ∀ t ∈ Icc (0 : ℝ) τ, X t 1 ≤ 13/5 := by
    apply ceiling (f := fun t => X t 1) (d := fun t => field 0 (X t) 1)
    · norm_num [run.start]
    · exact fun t ht => hasDerivWithinAt_pi.mp (run.left t ht) 1
    · intro t ht excess
      change X t 0 - X t 1 - (X t 1 * (0 - X t 4) - X t 4) ≤ 0
      simp only [empty t ht, sub_zero, mul_zero]
      linarith [pre_faces first t ht, empty t ht]
  have lag₂ := lag_post run.right p₂ (fun t ht => hpool t (right ht))
    (by linarith [lag₀ τ join, (p₀ τ join 3).1])
  have second : Phase X 2 τ 100 (9/40) (3/2) (13/5) :=
    ⟨run.right, p₂, fun t ht => supply_post (p₂ t ht) (hb t (right ht)) (lag₂ t ht),
      fun t ht => (hb t (right ht)).2.1,
      (show X τ 0 ≤ alpha from (p₀ τ join 0).2).trans (by norm_num [alpha]),
      by linarith [pre τ join, empty τ join]⟩
  intro t ht
  rcases le_total t τ with before | after
  · exact pre t ⟨ht.1, before⟩
  refine ceiling (f := fun s => X s 1) (d := fun s => field 2 (X s) 1)
    (pre τ join) (fun s hs => hasDerivWithinAt_pi.mp (run.right s hs) 1) ?_ t ⟨after, ht.2⟩
  intro s hs excess
  have room : 0 ≤ 33/5 - X s 4 := by linarith [(hb s (right hs)).2.1]
  change X s 0 - X s 1 - (X s 1 * (2 - X s 4) - X s 4) ≤ 0
  linarith only [post_faces second s hs, mul_nonneg (sub_nonneg.mpr excess.le) room]

end SAIF
