import FullOrbit.ReflectBounds
import FullOrbit.TripleBridge

/-! Enter the triple-zero table and discharge the Volterra condition
on every prefix. -/

noncomputable section
namespace FullOrbit.Triple
open Real Set TripleGoals

variable {L d w z r B a b : ℝ} {X Y : Arc L}

private lemma window (hp : d < 2*π) (hl : 1 ≤ w) (hu : w^3 ≤ 11)
    (hz : 0 ≤ z) (hc : 6/100 ≤ z*(w^3-3*w*w/2+1/2)) :
    Window d w z := by
  refine ⟨hl,hu,hz,?_⟩
  unfold price
  linarith only [Table.gap_pos hp,hc]

private lemma use_row (E : FilterGoals.Taylor) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Icc 0 L) (hp : d < 2*π)
    (h : Window d w z) (g : Split d r B) (ha : a ∈ Icc 35 100) (hb : b ∈ Icc 35 100)
    (row : Row d w z a r b B) :
    ∃ A B C, Reflect.Bounds X Y d A B C :=
  ⟨_,_,_,estimates E hp h g ha hb row, continuous_rate _ _ _ _,continuous_rate _ _ _ _,
    budget hm hx hy hd h ha,(budget hm hx hy hd h hb).le,
    fun _ hu => rate_nn h hb hu.1,fun _ hu => radius hm hx hy hd hp g hu⟩

private lemma first_rows (E : FilterGoals.Taylor) (T : Rows)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Icc 0 L)
    (hp : d < 2*π) (hl : 7/5 ≤ d) (hu : d ≤ 4800/1000) :
    ∃ A B C, Reflect.Bounds X Y d A B C := by
  rcases le_or_gt d (3000/1000) with h₁|h₁
  · refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.first d ⟨by linarith,h₁⟩)
    · apply window hp <;> norm_num
    · apply early hd.1 <;> norm_num
    all_goals constructor <;> norm_num
  rcases le_or_gt d (3600/1000) with h₂|h₂
  · refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.second d ⟨h₁.le,h₂⟩)
    · apply window hp <;> norm_num
    · apply early hd.1 <;> norm_num
    all_goals constructor <;> norm_num
  rcases le_or_gt d (3800/1000) with h₃|h₃
  · refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.third d ⟨h₂.le,h₃⟩)
    · apply window hp <;> norm_num
    · refine late hp le_rfl h₂.le ?_ ?_ ?_ <;> norm_num [lateBound,FilterGoals.gap]
    all_goals constructor <;> norm_num
  rcases le_or_gt d (4400/1000) with h₄|h₄
  · refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.fourth d ⟨h₃.le,h₄⟩)
    · apply window hp <;> norm_num
    · refine late hp ?_ h₃.le ?_ ?_ ?_ <;> norm_num [lateBound,FilterGoals.gap]
    all_goals constructor <;> norm_num
  refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.fifth d ⟨h₄.le,hu⟩)
  · apply window hp <;> norm_num
  · refine late hp ?_ h₄.le ?_ ?_ ?_ <;> norm_num [lateBound,FilterGoals.gap]
  all_goals constructor <;> norm_num

private lemma last_rows (E : FilterGoals.Taylor) (T : Rows)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Icc 0 L)
    (hp : d < 2*π) (hl : 4800/1000 ≤ d) :
    ∃ A B C, Reflect.Bounds X Y d A B C := by
  rcases le_or_gt d (5000/1000) with h₁|h₁
  · refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.sixth d ⟨hl,h₁⟩)
    · apply window hp <;> norm_num
    · refine late hp ?_ hl ?_ ?_ ?_ <;> norm_num [lateBound,FilterGoals.gap]
    all_goals constructor <;> norm_num
  rcases le_or_gt d (5500/1000) with h₂|h₂
  · refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.seventh d ⟨h₁.le,h₂⟩)
    · apply window hp <;> norm_num
    · refine late hp ?_ h₁.le ?_ ?_ ?_ <;> norm_num [lateBound,FilterGoals.gap]
    all_goals constructor <;> norm_num
  rcases le_or_gt d (5600/1000) with h₃|h₃
  · refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.eighth d ⟨h₂.le,h₃⟩)
    · apply window hp <;> norm_num
    · refine late hp ?_ h₂.le ?_ ?_ ?_ <;> norm_num [lateBound,FilterGoals.gap]
    all_goals constructor <;> norm_num
  rcases le_or_gt d (5900/1000) with h₄|h₄
  · refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.ninth d ⟨h₃.le,h₄⟩)
    · apply window hp <;> norm_num
    · refine late hp ?_ h₃.le ?_ ?_ ?_ <;> norm_num [lateBound,FilterGoals.gap]
    all_goals constructor <;> norm_num
  refine use_row E hm hx hy hd hp ?_ ?_ ?_ ?_ (T.tenth d ⟨h₄.le,Table.allowed hp⟩)
  · apply window hp <;> norm_num
  · refine late hp ?_ h₄.le ?_ ?_ ?_ <;> norm_num [lateBound,FilterGoals.gap]
  all_goals constructor <;> norm_num

theorem bound (E : FilterGoals.Taylor) (T : Rows) (h : L < 2*π)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π)
    (ax : AbsolutelyContinuousOnInterval X.q 0 L)
    (ay : AbsolutelyContinuousOnInterval Y.q 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) :
    TripleBound X Y := by
  intro d hd
  rcases le_or_gt d (7/5) with hs|hs
  · exact Reflect.small h hm hd hs
  have hc := Ioc_subset_Icc_self hd
  have hp := hd.2.trans_lt h
  have estimates : ∃ A B C, Reflect.Bounds X Y d A B C := by
    rcases le_total d (4800/1000) with ht|ht
    · exact first_rows E T hm hx hy hc hp hs.le ht
    exact last_rows E T hm hx hy hc hp ht
  obtain ⟨A,B,C,b⟩ := estimates
  exact Reflect.large hd hp ax ay hm b

end FullOrbit.Triple
