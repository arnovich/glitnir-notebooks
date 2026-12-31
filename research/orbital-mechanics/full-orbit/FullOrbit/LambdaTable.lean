import FullOrbit.LambdaEntry

/-! A finite table replaces the two analytic assumptions for two double zeros. -/

noncomputable section
namespace FullOrbit
open Set Real FilterGoals

variable {L d : ℝ} {X Y : Arc L}

namespace Table

theorem table_test (E : Taylor) (rows : Rows)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (ht : d < 2*π) (h₀ : 7/5 ≤ d) : ∃ u, LambdaTest X Y d u (basic d) := by
  rcases le_or_gt d 2 with h₁|h₁
  · exact ⟨_,early_row E hm hx hy hd ht h₀ (by norm_num) (rows.first d ⟨by linarith,h₁⟩)⟩
  rcases le_or_gt d (2700/1000) with h₂|h₂
  · exact ⟨_,early_row E hm hx hy hd ht h₀ (by norm_num) (rows.second d ⟨h₁.le,h₂⟩)⟩
  rcases le_or_gt d 3 with h₃|h₃
  · exact ⟨_,early_row E hm hx hy hd ht h₀ le_rfl (rows.third d ⟨h₂.le,h₃⟩)⟩
  rcases le_or_gt d (3100/1000) with h₄|h₄
  · refine ⟨_,middle_row E hm hx hy hd ht h₃.le ?_ ?_ ?_ (rows.fourth d ⟨h₃.le,h₄⟩)⟩
    · unfold gap; constructor <;> linarith
    · constructor <;> linarith
    constructor <;> norm_num
  rcases le_or_gt d (3750/1000) with h₅|h₅
  · refine ⟨_,middle_row E hm hx hy hd ht h₃.le ?_ ?_ ?_ (rows.fifth d ⟨h₄.le,h₅⟩)⟩
    · unfold gap; constructor <;> linarith
    · constructor <;> linarith
    constructor <;> linarith
  rcases le_or_gt d 4 with h₆|h₆
  · refine ⟨_,middle_row E hm hx hy hd ht h₃.le ?_ ?_ ?_ (rows.sixth d ⟨h₅.le,h₆⟩)⟩
    · unfold gap; constructor <;> linarith
    · constructor <;> norm_num
    constructor <;> linarith
  rcases le_or_gt d (5250/1000) with h₇|h₇
  · refine ⟨_,middle_row E hm hx hy hd ht h₃.le ?_ ?_ ?_ (rows.seventh d ⟨h₆.le,h₇⟩)⟩
    · unfold gap; constructor <;> linarith
    · constructor <;> norm_num
    constructor <;> norm_num
  exact ⟨_,late_row E hm hx hy hd ht h₇.le (rows.eighth d ⟨h₇.le,allowed ht⟩)⟩

end Table

/-- All clamped prefixes are excluded by the finite table and the triple-zero estimate. -/
theorem separated_of_table (E : Taylor) (rows : Rows) (h : L < 2*π)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (p : TripleBound X Y) :
    Separated (field X Y) := by
  apply separated_of_no_clamp h hm p
  intro T d hd k v j kt vt nn
  rcases le_or_gt d (7/5) with hs|hs
  · exact Lambda.small_no_clamp h hm p T hd hs k v j kt vt nn
  obtain ⟨u,test⟩ := Table.table_test E rows hm hx hy hd (hd.2.trans_lt h) hs.le
  exact Lambda.excludes_clamp T h hm hd test k v j kt vt nn

end FullOrbit
