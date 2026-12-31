import FullOrbit.ReflectOrder
import FullOrbit.BudgetCore

/-! The excess angular clock term satisfies the reflection hypotheses. -/

noncomputable section
namespace FullOrbit.Reflect
open Real Set MeasureTheory

variable {L x y d : ℝ} {X Y : Arc L}

/-- All terms after the first variation in the clock derivative. -/
def excess (X Y : Arc L) (s : ℝ) : ℝ := D X Y s/2-1-3*(1-rho X Y s)

lemma cont_excess (X Y : Arc L) : ContinuousOn (excess X Y) (Icc 0 L) :=
  (((cD X Y).div_const 2).sub continuousOn_const).sub
    ((continuousOn_const.sub (Budget.cm_rho X Y)).const_mul 3)

private lemma deficit (hq : AbsolutelyContinuousOnInterval X.q 0 L)
    (hx : x ∈ Icc 0 y) (hy : y ∈ Icc 0 L) (h : y < 2*π) :
    (1-X.x x)*ker y ≤ (1-X.x y)*ker x := by
  rcases hx.1.eq_or_lt with he|ha
  · rw [← he,X.x0]
    simp [ker]
  have sub : uIcc 0 y ⊆ uIcc 0 L := by
    rw [uIcc_of_le X.ht,uIcc_of_le hy.1]
    exact Icc_subset_Icc_right hy.2
  have iy := (hq.mono sub).intervalIntegrable_deriv
  have iy' := iy.continuousOn_mul (ker_cont y).continuousOn
  have sx : uIcc 0 x ⊆ uIcc 0 y := by
    rw [uIcc_of_le hy.1,uIcc_of_le ha.le]
    exact Icc_subset_Icc_right hx.2
  have sy : uIcc x y ⊆ uIcc 0 y := by
    rw [uIcc_of_le hy.1,uIcc_of_le hx.2]
    exact Icc_subset_Icc_left ha.le
  have ix := (iy.mono_set sx).continuousOn_mul (ker_cont x).continuousOn
  have nz (t : ℝ) (ht : t ∈ Ioo 0 y) : 0 ≤ deriv X.q t := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2))]
    exact X.mono.derivWithin_nonneg
  rw [Budget.inverse hq ⟨ha.le,hx.2.trans hy.2⟩,Budget.inverse hq hy,
    ← intervalIntegral.integral_add_adjacent_intervals (iy'.mono_set sx) (iy'.mono_set sy),
    add_mul,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const]
  apply le_add_of_le_of_nonneg
  · apply intervalIntegral.integral_mono_on_of_le_Ioo ha.le
      (ix.mul_const _) ((iy'.mono_set sx).mul_const _)
    intro t ht
    have hh := ordinary_order h (show x ∈ Ioc 0 y from ⟨ha,hx.2⟩) ht.1.le
    rw [k_eq (by linarith [ht.2] : 0 ≤ x-t),k_eq (by linarith [ht.2,hx.2] : 0 ≤ y-t)] at hh
    have hz := mul_le_mul_of_nonneg_right hh (nz t ⟨ht.1,ht.2.trans_le hx.2⟩)
    linarith only [hz]
  apply mul_nonneg _ (ker_nn _)
  have iz := intervalIntegral.integral_mono_on_of_le_Ioo hx.2
    (intervalIntegrable_const (c := (0:ℝ))) (iy'.mono_set sy)
    (fun t ht => mul_nonneg (ker_nn _) (nz t ⟨ha.trans ht.1,ht.2⟩))
  simpa using iz

private structure Ratio (a b u v : ℝ) : Prop where
  pos : 0 ≤ u
  mono : u ≤ v
  order : u*b ≤ v*a

namespace Ratio
variable {a b u v r s : ℝ}

private lemma add (hu : Ratio a b u v) (hr : Ratio a b r s) : Ratio a b (u+r) (v+s) :=
  ⟨add_nonneg hu.pos hr.pos, add_le_add hu.mono hr.mono, by
    rw [add_mul,add_mul]; exact add_le_add hu.order hr.order⟩

private lemma times (hu : Ratio a b u v) (ha : 0 ≤ a) (hr : 0 ≤ r) (hs : r ≤ s) :
    Ratio a b (u*r) (v*s) := by
  refine ⟨mul_nonneg hu.pos hr,mul_le_mul hu.mono hs hr (hu.pos.trans hu.mono),?_⟩
  have h := mul_le_mul hu.order hs hr (mul_nonneg (hu.pos.trans hu.mono) ha)
  linarith only [h]

private lemma mul (hu : Ratio a b u v) (ha : 0 ≤ a) (hr : Ratio a b r s) :
    Ratio a b (u*r) (v*s) := hu.times ha hr.pos hr.mono

end Ratio

private def stretch (x : ℝ) := (1-x) * (1/x)
private def expansion (x y : ℝ) :=
  let a := stretch x
  let b := stretch y
  (a*a+b*b+(a*b)*4+(a*a)*b+(b*b)*a+(a*(1-x))*3+(b*(1-y))*3)*(1/2)

private lemma eq_expand (hs : x ∈ Icc 0 L) :
    excess X Y x = expansion (X.x x) (Y.x x) := by
  have a := X.pos x hs
  have b := Y.pos x hs
  unfold excess D rho expansion stretch
  dsimp
  field_simp
  ring

private lemma growth (ha : 0 < ker x) (hb : ker x ≤ ker y) (hx : x ∈ Icc 0 y)
    (hy : y ∈ Icc 0 L) (h : y < 2*π) (hq : AbsolutelyContinuousOnInterval X.q 0 L) :
    Ratio (ker x) (ker y) (1-X.x x) (1-X.x y) := by
  have nn := sub_nonneg.mpr (X.one x ⟨hx.1,hx.2.trans hy.2⟩)
  have he := deficit hq hx hy h
  exact ⟨nn,(mul_le_mul_iff_left₀ ha).mp ((mul_le_mul_of_nonneg_left hb nn).trans he),he⟩

private lemma grow_ratio (ha : 0 < ker x) (hb : ker x ≤ ker y) (hx : x ∈ Icc 0 y)
    (hy : y ∈ Icc 0 L) (h : y < 2*π)
    (hq : AbsolutelyContinuousOnInterval X.q 0 L)
    (hr : AbsolutelyContinuousOnInterval Y.q 0 L) :
    Ratio (ker x) (ker y) (excess X Y x) (excess X Y y) := by
  have hs : x ∈ Icc 0 L := ⟨hx.1,hx.2.trans hy.2⟩
  have m := growth ha hb hx hy h hq
  have n := growth ha hb hx hy h hr
  have a : Ratio (ker x) (ker y) (stretch (X.x x)) (stretch (X.x y)) :=
    m.times ha.le (one_div_nonneg.mpr (X.pos x hs).le)
      (one_div_le_one_div_of_le (X.pos y hy) (by linarith [m.mono]))
  have b : Ratio (ker x) (ker y) (stretch (Y.x x)) (stretch (Y.x y)) :=
    n.times ha.le (one_div_nonneg.mpr (Y.pos x hs).le)
      (one_div_le_one_div_of_le (Y.pos y hy) (by linarith [n.mono]))
  rw [eq_expand hs,eq_expand hy]
  have aa := a.mul ha.le a
  have bb := b.mul ha.le b
  have ab := (a.mul ha.le b).times ha.le (by norm_num : (0:ℝ) ≤ 4) le_rfl
  have am := (a.mul ha.le m).times ha.le (by norm_num : (0:ℝ) ≤ 3) le_rfl
  have bn := (b.mul ha.le n).times ha.le (by norm_num : (0:ℝ) ≤ 3) le_rfl
  have r := ((aa.add bb).add ab).add (aa.mul ha.le b)
  exact (((r.add (bb.mul ha.le a)).add am).add bn).times ha.le (by norm_num) le_rfl

lemma shape (hd : d ∈ Icc 0 L) (hp : d < 2*π)
    (hq : AbsolutelyContinuousOnInterval X.q 0 L)
    (hr : AbsolutelyContinuousOnInterval Y.q 0 L) :
    Shape d (excess X Y) := by
  have origin : excess X Y 0 = 0 := by norm_num [excess,D,rho,X.x0,Y.x0]
  refine ⟨(cont_excess X Y).mono (Icc_subset_Icc_right hd.2),?_,?_,?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with he|ha
    · rw [← he,origin]
    have hl := hx.2.trans_lt hp
    exact (grow_ratio (ker_pos ha hl) le_rfl (right_mem_Icc.mpr ha.le)
      ⟨ha.le,hx.2.trans hd.2⟩ hl hq hr).pos
  · intro x y hx hxy hy h
    rcases hx.eq_or_lt with he|ha
    · rw [← he,origin]; simp [ker]
    have hb : ker x ≤ ker y := sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi hx hy hxy) _
    exact (grow_ratio (ker_pos ha (hxy.trans_lt (h.trans_lt hp))) hb ⟨hx,hxy⟩
      ⟨hx.trans hxy,h.trans hd.2⟩ (h.trans_lt hp) hq hr).order
  intro x hx hy he
  have ha : 0 < x := by linarith
  have hb : ker x ≤ ker (2*π-x) := by rw [ker,ker,cos_two_pi_sub]
  exact (grow_ratio (ker_pos ha (by linarith [pi_pos])) hb ⟨hx,by linarith⟩
    ⟨by linarith,he.trans hd.2⟩ (he.trans_lt hp) hq hr).mono

end FullOrbit.Reflect
