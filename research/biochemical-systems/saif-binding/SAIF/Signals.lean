import SAIF.Risk
import SAIF.Robust

/-! # Opposite changes in free and total output

The reference for a fractional change is the amount present when
binding begins. The tolerance band has a different reference, namely
the target of two. At the switch the new sites are unoccupied,
so free and total output have the same baseline.
-/

namespace SAIF
open Set Tube

variable {τ L : ℝ} {X : ℝ → State}

theorem before_loading (hτ : τ ∈ Icc (14:ℝ) 87) (hx : LoadBounds τ L X) :
    X τ 1 ∈ Ioo (192/100:ℝ) (193/100) ∧ X τ 4 = 0 := by
  obtain ⟨entry,empty⟩ := waiting_at hτ hx
  have H := (hold (q := waiting) waitFixed hx.run.left (by linarith [hτ.1] : 0 ≤ τ)
    (by linarith) entry τ ⟨le_rfl,le_rfl⟩).1
  norm_num [mid_milli] at H ⊢
  exact ⟨H,empty⟩

/-- The immediate rate change in free output is exactly cancelled by
the change in binding. These are field values on the two sides. -/
theorem binding_balance (p : State) (L : ℝ) :
    field L p 1 - field 0 p 1 = -L * p 1 ∧
    field L p 1 + field L p 4 = p 0 - p 1 - p 4/5 := by
  norm_num [field,flux]
  ring

def Opposed (τ : ℝ) (X : ℝ → State) (fall rise : ℝ) : Prop :=
  ∃ m ∈ Ioo (τ+1/2) (τ+3/5), (∀ t ∈ Icc τ 100, t ≠ m → X m 1 < X t 1) ∧
    (0 < X τ 1 ∧ X τ 4 = 0) ∧ X m 1 < 9/5 ∧ X m 1 + X m 4 ∈ Ioo (9/5:ℝ) (11/5) ∧
    fall * X τ 1 < X τ 1 - X m 1 ∧
    rise * (X τ 1 + X τ 4) < X m 1 + X m 4 - (X τ 1 + X τ 4)

theorem opposed_near (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Ioc (boundary τ) (36/100))
    (hx : LoadBounds τ L X) : Opposed τ X (1/16) (1/200) := by
  obtain ⟨⟨lo,hi⟩,empty⟩ := before_loading hτ hx
  obtain ⟨_,m,hm,_,least,out,total,_⟩ := hidden_deficit hτ hL hx
  refine ⟨m,hm,least,⟨by linarith,empty⟩,out.2,⟨?_,?_⟩,?_,?_⟩ <;>
    linarith [out.2,total.1,total.2]

theorem opposed_large (hτ : τ ∈ Icc (14:ℝ) 87) (hL : L ∈ Icc (19/10:ℝ) (21/10))
    (hx : LoadBounds τ L X) : Opposed τ X (29/100) (6/100) := by
  obtain ⟨⟨lo,hi⟩,empty⟩ := before_loading hτ hx
  obtain ⟨_,_,_,_,⟨m,hm,_,least,out,total⟩,_⟩ := five_percent hτ hL hx
  refine ⟨m,hm,least,⟨by linarith,empty⟩,?_,⟨?_,total.2⟩,?_,?_⟩ <;>
    linarith [out.2,total.1]

end SAIF
