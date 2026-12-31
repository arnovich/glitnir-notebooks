import SAIF.Coverage

/-! # Passage through a single rectangle

Stop the actual solution at any time up to the end of the segment.
This lets the final segment extend past the observation horizon without
extending the solution there.
-/

namespace SAIF.Tube.Strip
open Set

/-- Capacity endpoints use ten-thousandths. -/
def dose (n : ℕ) : Ball := ⟨Nat.mul n 100000000000000,0,0⟩

noncomputable def capacityUnit (n : ℕ) : ℝ := n / 10000

theorem dose_mid (n : ℕ) : (dose n).mid = capacityUnit n := by
  change (((n * 100000000000000 : ℕ) : ℝ) - (0 : ℕ)) / scale = _
  norm_num [scale, capacityUnit]
  ring

structure Family where
  mode : Bool
  low : ℕ
  high : ℕ
  goals : List Window

noncomputable def Family.capacity (B : Family) (w : ℝ) :=
  line w (dose B.low).mid (dose B.high).mid

def Family.check (B : Family) (l h : ℕ) (moving : Bool) (x y : Pair) : Bool :=
  let p := arcs (dose B.low) (milli h) moving x.left y.left
  let q := arcs (dose B.high) (milli h) moving x.right y.right
  let v := probe B.mode (dose B.low) (dose B.high) (curves p) (curves q) x.radius y.radius
  Nat.blt 0 h && covers B.goals l (Nat.add l h) v &&
    test B.mode (dose B.low) (dose B.high) (milli h) p q x.radius y.radius

private theorem loc_start (L h : Ball) (m : Bool) (x y : Row Ball) :
    loc (arcs L h m x y) 0 = mids x := funext (arcs_start L h m x y)

private theorem loc_end (L h : Ball) (m : Bool) (x y : Row Ball) :
    loc (arcs L h m x y) 1 = mids y := funext (arcs_end L h m x y)

theorem Family.passage {B : Family} {l h : ℕ} {moving : Bool} {x y : Pair}
    {τ t w : ℝ} {X : ℝ → State} (ok : B.check l h moving x y = true)
    (hw : w ∈ Icc (0:ℝ) 1) (hs : solves (B.capacity w) τ 100 X)
    (ht : τ + tick l ≤ t) (ht' : t ≤ 100)
    (start : x.near B.mode w (coord (X (τ+tick l)))) :
    (t < τ + tick (l+h) → Meets B.goals (t-τ) (snapshot (B.capacity w) (coord (X t)))) ∧
    (τ + tick (l+h) ≤ t → y.near B.mode w (coord (X (τ+tick (l+h))))) := by
  simp only [Family.check, Bool.and_eq_true] at ok
  obtain ⟨⟨positive, covered⟩, valid⟩ := ok
  let p := arcs (dose B.low) (milli h) moving x.left y.left
  let q := arcs (dose B.high) (milli h) moving x.right y.right
  let a := τ + tick l
  let d := (milli h).mid
  have ha : τ ≤ a := le_add_of_nonneg_right (by unfold tick; positivity)
  have length : τ + tick (l+h) = a + d := by rw [tick_add, ← tick_milli h, ← add_assoc]
  have dp : 0 < d := by
    have := Nat.blt_eq.mp positive
    unfold d
    rw [mid_milli]
    positivity
  have section_bound (T : ℝ) (hT : T ≤ 1) (last : a + d*T ≤ 100) :
      ∀ s ∈ Icc 0 T, ∀ i, |mix (realFrame B.mode)
        (coord (X (a + d*s)) - chord w (loc p s) (loc q s)) i| ≤
          affine (mids x.radius) (mids y.radius) s i := by
    have span : ∀ s ∈ Icc 0 T, a + d*s ∈ Icc τ 100 := by
      intro s hs'
      exact ⟨ha.trans (le_add_of_nonneg_right (mul_nonneg dp.le hs'.1)),
        (add_le_add_right (mul_le_mul_of_nonneg_left hs'.2 dp.le) _).trans last⟩
    apply sound valid hw hT (normalized hs span)
    simp only [mul_zero, add_zero, loc_start]
    exact start
  rw [length]
  constructor
  · intro inside
    let T := (t-a)/d
    have hT : T ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht) dp.le, (div_le_iff₀ dp).mpr (by linarith)⟩
    have last : a + d*T = t := by unfold T; rw [mul_div_cancel₀ _ dp.ne', add_sub_cancel]
    have bound := section_bound T hT.2 (last.trans_le ht') T ⟨hT.1, le_rfl⟩
    rw [last] at bound
    simp only [test, Bool.and_eq_true] at valid
    have hv := probe_ok (L := dose B.low) (K := dose B.high) hw hT
      (fun i => (p i).value_fits T) (fun i => (q i).value_fits T) valid.1.2 bound
    apply covers_ok covered hv
    change t-τ ∈ Ico (tick l) (tick (l+h))
    constructor <;> linarith
  · intro done
    have bound := section_bound 1 le_rfl (by rw [mul_one]; exact done.trans ht') 1
      ⟨zero_le_one, le_rfl⟩
    simp only [p, q, mul_one, loc_end, affine, one_mul, add_sub_cancel] at bound
    exact bound

end SAIF.Tube.Strip
