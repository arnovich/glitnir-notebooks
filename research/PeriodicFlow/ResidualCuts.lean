import PeriodicFlow.WalkComparison

/-! A sequence of finite cuts followed by a uniform bound on the infinite tail.
The rate primitives need only be monotone. -/
noncomputable section
namespace PeriodicFlow
open Real Set

/-- On each interval the loss enters before multiplication by the stability factor. -/
inductive ResidualCuts (D C : ℝ → ℝ) : ℝ → ℝ → Prop where
  | tail {u x y : ℝ} (pass : y < 1)
      (rest : ∀ t, u ≤ t → (x + (D t - D u)) * exp (C t - C u) ≤ y) :
      ResidualCuts D C u x
  | cut {u v x y : ℝ} (ordered : u ≤ v)
      (advance : (x + (D v - D u)) * exp (C v - C u) ≤ y)
      (rest : ResidualCuts D C v y) : ResidualCuts D C u x

theorem residual_advance {x u v s : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : u ≤ v)
    (hs : 0 ≤ s) : x + u ≤ (x + v) * exp s :=
  (add_le_add_right hv _).trans (le_mul_of_one_le_right
    (add_nonneg hx (hu.trans hv)) (one_le_exp_iff.mpr hs))

theorem ResidualCuts.prefix {D C : ℝ → ℝ} {u x : ℝ} (cuts : ResidualCuts D C u x)
    (hD : MonotoneOn D (Ici 0)) (hC : MonotoneOn C (Ici 0)) (hu : 0 ≤ u) (hx : 0 ≤ x)
    {s t : ℝ} (hs : u ≤ s) (ht : s ≤ t) :
    (x + (D s - D u)) * exp (C t - C s) < 1 := by
  induction cuts generalizing s t with
  | @tail u x y pass rest =>
    have lu := hD hu (hu.trans hs) hs
    have ls := hD (hu.trans hs) (hu.trans (hs.trans ht)) ht
    have c := hC hu (hu.trans hs) hs
    exact lt_of_le_of_lt (mul_le_mul (by linarith : x + (D s-D u) ≤ x + (D t-D u))
      (exp_le_exp.mpr (by linarith : C t-C s ≤ C t-C u)) (exp_pos _).le (by linarith))
      ((rest _ (hs.trans ht)).trans_lt pass)
  | @cut u v x y ordered advance _ ih =>
    have hv := hu.trans ordered
    have dx := sub_nonneg.mpr (hD hu hv ordered)
    have cx := sub_nonneg.mpr (hC hu hv ordered)
    have hy := (residual_advance hx dx le_rfl cx).trans advance
    have hy0 := (add_nonneg hx dx).trans hy
    rcases le_total v s with h | h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (by linarith : x + (D s-D u) ≤ y + (D s-D v)) (exp_pos _).le) (ih hv hy0 h ht)
    have dc := hD (hu.trans hs) hv h
    have du := hD hu (hu.trans hs) hs
    have cu := hC hu (hu.trans hs) hs
    have base := mul_le_mul (by linarith : x + (D s-D u) ≤ x + (D v-D u))
      (exp_le_exp.mpr (by linarith : C v-C s ≤ C v-C u)) (exp_pos _).le (by linarith)
    rcases le_total t v with h' | h'
    · have cv := hC (hu.trans (hs.trans ht)) hv h'
      have cap : y < 1 := by simpa using ih hv hy0 le_rfl le_rfl
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith : C t - C s ≤ C v - C s)) (by linarith))
        ((base.trans advance).trans_lt cap)
    have cap : y * exp (C t - C v) < 1 := by simpa using ih hv hy0 le_rfl h'
    rw [show C t - C s = C v-C s + (C t-C v) by ring,exp_add,← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (base.trans advance) (exp_pos _).le) cap

end PeriodicFlow
