import SAIF.Direction

/-! # Returning to the original time variable

A moving segment is followed to its endpoint. The constant terminal box can
instead be stopped at any real time. This is what permits an arbitrary
switch, including one strictly between any two clock values.
-/

namespace SAIF.Tube
open Set

theorem segment {mode : Direction} {f : Bool} {L h low high : Ball} {moving : Bool} {x y r s : Row Ball}
    {a b l : ℝ} {X : ℝ → State}
    (ok : test f L h low high (arcs L h moving x y) r s = true)
    (slope : mode.check L (extent f (fun i => (arcs L h moving x y i).curve) r s) = true)
    (hs : solves L.mid a b X) (hl : a ≤ l) (hr : l + h.mid ≤ b) (hh : 0 < h.mid)
    (start : inside f x r (coord (X l))) :
    (∀ t ∈ Icc l (l + h.mid), X t 1 ∈ Ioo low.mid high.mid ∧
      mode.holds L.mid (X t)) ∧
    inside f y s (coord (X (l + h.mid))) := by
  have span : ∀ t ∈ Icc (0 : ℝ) 1, l + h.mid * t ∈ Icc a b := by
    intro t ht
    exact ⟨hl.trans (le_add_of_nonneg_right (mul_nonneg hh.le ht.1)),
      (add_le_add_right (mul_le_of_le_one_right hh.le ht.2) _).trans hr⟩
  have bound := test_sound ok le_rfl (normalized hs span) (by
    simp only [mul_zero, add_zero]
    exact start)
  constructor
  · intro t ht
    have hu : (t - l) / h.mid ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le,
        (div_le_iff₀ hh).mpr (by linarith [ht.2])⟩
    have out := bound _ hu
    rw [mul_div_cancel₀ _ hh.ne', add_sub_cancel] at out
    refine ⟨out.1, Direction.sound slope ?_⟩
    exact has_extent hu (fun i => (arcs L h moving x y i).value_fits _) out.2
  · have final := (bound 1 ⟨zero_le_one, le_rfl⟩).2
    simp only [mul_one, arcs_end, affine, one_mul, add_sub_cancel] at final
    exact final

/-- A stationary arc never moves its centre, even for a fractional segment. -/
theorem constant_arc (L h : Ball) (x : Row Ball) (i : Fin 5) (t : ℝ) :
    (arcs L h false x x i).value t = (x i).mid := by
  let z : Ball := ⟨0,0,0⟩
  change Quintic.val (x i).mid z.mid z.mid (x i).mid z.mid z.mid t = _
  rw [show z.mid = 0 by simp [z, Ball.mid]]
  simp [Quintic.val, Quintic.cubic, Quintic.quartic, Quintic.quintic]

theorem stationary {f : Bool} {L h low high : Ball} {x r : Row Ball}
    {a b l : ℝ} {X : ℝ → State}
    (ok : test f L h low high (arcs L h false x x) r r = true)
    (hs : solves L.mid a b X) (hl : a ≤ l) (hr : b ≤ l + h.mid) (hh : 0 < h.mid)
    (start : inside f x r (coord (X l))) :
    ∀ t ∈ Icc l b, X t 1 ∈ Ioo low.mid high.mid ∧ inside f x r (coord (X t)) := by
  have span : ∀ u ∈ Icc 0 ((b - l) / h.mid), l + h.mid * u ∈ Icc a b := by
    intro u hu
    refine ⟨hl.trans (le_add_of_nonneg_right (mul_nonneg hh.le hu.1)), ?_⟩
    linarith [(le_div_iff₀ hh).mp hu.2]
  have hT : (b - l) / h.mid ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
  have bound := test_sound ok hT (normalized hs span) (by
    simp only [mul_zero, add_zero]
    exact start)
  intro t ht
  have hu : (t - l) / h.mid ∈ Icc 0 ((b - l) / h.mid) :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le,
      div_le_div_of_nonneg_right (sub_le_sub_right ht.2 l) hh.le⟩
  have out := bound _ hu
  rw [mul_div_cancel₀ _ hh.ne', add_sub_cancel] at out
  refine ⟨out.1, ?_⟩
  have fin := out.2
  simp only [constant_arc, affine, sub_self, mul_zero, add_zero] at fin
  exact fin

end SAIF.Tube
