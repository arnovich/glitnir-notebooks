import FullOrbit.VolterraMoment

/-! A clamped nonnegative test cannot return to a double zero when
the second scalar inequality holds. -/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory Chord

variable {L x t s : ℝ} {X Y : Arc L}

/-- The tail integral in (5), using D instead of D/2 in both moments. -/
def tailBound (X Y : Arc L) (t s : ℝ) :=
  h (t-s)/h t * moment t (fun y => ramp (y-s)*h (t-y)) (D X Y)

def charge (X Y : Arc L) (t s : ℝ) :=
  tailBound X Y t s * (gain X Y s * ker s)

/-- Inequality (5) with the common positive denominator cleared. -/
def DoubleBound (X Y : Arc L) : Prop :=
  ∀ t ∈ Ioc 0 L, IntervalIntegrable (charge X Y t) volume 0 t ∧
    (∫ s in (0:ℝ)..t, charge X Y t s) < moment t (Q t) (D X Y)

namespace Chord

private def projected (X Y : Arc L) (t x s : ℝ) :=
  moment t (Q t) (D X Y) * A t x s - moment t (A t x) (D X Y) * Q t s

private lemma cp (X Y : Arc L) (t x : ℝ) : Continuous (projected X Y t x) :=
  (continuous_const.mul (ca t x)).sub (continuous_const.mul (cq t))

private lemma iD (X Y : Arc L) (ht : t ∈ Ioc 0 L) :
    IntervalIntegrable (D X Y) volume 0 t :=
  ((cD X Y).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1.le

private lemma projected_le (X Y : Arc L) (hl : L < 2*π)
    (ht : t ∈ Ioc 0 L) (hx : x ∈ Ioc 0 t) (hs : s ∈ Icc 0 t) :
    projected X Y t x s ≤ tailBound X Y t s := by
  let F := fun y => A t x s * Q t y - Q t s * A t x y
  have cf : Continuous F :=
    (continuous_const.mul (cq t)).sub (continuous_const.mul (ca t x))
  have eq : projected X Y t x s = moment t F (D X Y) := by
    unfold F projected
    rw [moment_sub t (cq t) (ca t x) (iD X Y ht)]
    ring
  rw [eq]
  unfold tailBound moment
  rw [← intervalIntegral.integral_const_mul]
  have c : Continuous (fun y => ramp (y-s)*h (t-y)) := by unfold ramp h; fun_prop
  refine intervalIntegral.integral_mono_on ht.1.le
    ((iD X Y ht).continuousOn_mul cf.continuousOn)
    (((iD X Y ht).continuousOn_mul c.continuousOn).const_mul _) ?_
  intro y hy
  dsimp only
  rw [← mul_assoc]
  have hi := bracket (ht.2.trans_lt hl) hs hy hx
  unfold F
  rw [mul_comm (A t x s)]
  exact mul_le_mul_of_nonneg_right hi (Dpos X Y y ⟨hy.1,hy.2.trans ht.2⟩).le

lemma tail_nonneg (X Y : Arc L) (hl : L < 2*π)
    (ht : t ∈ Ioc 0 L) (hs : s ∈ Icc 0 t) : 0 ≤ tailBound X Y t s := by
  have h₀ := projected_le X Y hl ht (show t ∈ Ioc 0 t from ⟨ht.1,le_rfl⟩) hs
  simpa [projected,A,moment] using h₀

variable (T : Test (field X Y))

private lemma igk (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (ht : t ∈ Ioc 0 L) :
    IntervalIntegrable (fun s => gain X Y s*T.k s) volume 0 t := by
  have sub : uIcc 0 t ⊆ Icc 0 L := uIcc_subset_Icc (left_mem_Icc.mpr X.ht) (Ioc_subset_Icc_self ht)
  have iu : uIcc 0 t ⊆ uIcc 0 L := by rwa [uIcc_of_le X.ht]
  exact ((gain_integrable hm).mono_set iu).mul_continuousOn (T.ck.mono sub)

private lemma eliminated (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hl : L < 2*π) (ht : t ∈ Ioc 0 L) (hx : x ∈ Ioc 0 t)
    (k : T.k 0 = 0) (v : T.v 0 = 0) (kt : T.k t = 0) (vt : T.v t = 0) :
    moment t (projected X Y t x) (fun s => gain X Y s*T.k s) =
      moment t (Q t) (D X Y)*(T.k x/ker x) := by
  have sub : moment t (projected X Y t x) (source T) =
      moment t (projected X Y t x) (fun s => gain X Y s*T.k s) -
      T.b * moment t (projected X Y t x) (D X Y) := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((igk T hm ht).continuousOn_mul (cp X Y t x).continuousOn)
        (((iD X Y ht).continuousOn_mul (cp X Y t x).continuousOn).const_mul _)]
    exact intervalIntegral.integral_congr (fun _ _ => by unfold source; ring)
  have h₀ : moment t (projected X Y t x) (D X Y) = 0 := by
    unfold projected
    rw [moment_sub t (ca t x) (cq t) (iD X Y ht)]
    ring
  rw [h₀,mul_zero,sub_zero] at sub
  rw [← sub]
  unfold projected
  rw [moment_sub t (ca t x) (cq t) (iSource T hm (Ioc_subset_Icc_self ht)),
    moment_q T hm (Ioc_subset_Icc_self ht) k v kt vt,mul_zero,sub_zero,
    moment_a T hm hl ht hx k v kt]

private lemma bounded (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hl : L < 2*π) (ht : t ∈ Ioc 0 L) (k : T.k 0 = 0)
    (v : T.v 0 = 0) (kt : T.k t = 0) :
    BddAbove ((fun x => T.k x / ker x) '' Ioc 0 t) := by
  let f := fun s => |source T s|
  have i := iSource T hm (Ioc_subset_Icc_self ht)
  refine ⟨moment t (g t) f,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change T.k x / ker x ≤ _
  rw [← moment_a T hm hl ht hx k v kt]
  refine intervalIntegral.integral_mono_on ht.1.le
    (i.continuousOn_mul (ca t x).continuousOn)
    (i.abs.continuousOn_mul (cg t).continuousOn) ?_
  intro s hs
  have hn := g_le (ht.2.trans_lt hl) hs.1 hx
  have hp : 0 ≤ g x s := by unfold g; positivity
  exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hn))
    (mul_le_mul_of_nonneg_right (sub_le_self _ hp) (abs_nonneg _))

private lemma q_positive (X Y : Arc L) (hl : L < 2*π) (ht : t ∈ Ioc 0 L) :
    0 < moment t (Q t) (D X Y) := by
  have sub : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc_right ht.2
  have hp : t/2 ∈ Icc 0 t := by constructor <;> linarith [ht.1]
  refine intervalIntegral.integral_pos ht.1
    ((cq t).continuousOn.mul ((cD X Y).mono sub))
    (fun s hs => mul_nonneg (q_nn (ht.2.trans_lt hl) (Ioc_subset_Icc_self hs))
      (Dpos X Y _ (sub (Ioc_subset_Icc_self hs))).le)
    ⟨t/2,hp,mul_pos ?_ (Dpos X Y _ (sub hp))⟩
  unfold Q
  apply mul_pos <;> apply h_pos <;> linarith [ht.1,ht.2]

theorem no_clamp (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hl : L < 2*π) (ht : t ∈ Ioc 0 L) (bound : DoubleBound X Y)
    (k : T.k 0 = 0) (v : T.v 0 = 0) (kt : T.k t = 0) (vt : T.v t = 0)
    (nn : ∀ s ∈ Ioc 0 t, 0 ≤ T.k s) (pos : ∃ s ∈ Ioc 0 t, 0 < T.k s) : False := by
  let V := (fun x => T.k x / ker x) '' Ioc 0 t
  let M := sSup V
  have bd := bounded T hm hl ht k v kt
  have le (s : ℝ) (hs : s ∈ Ioc 0 t) : T.k s / ker s ≤ M :=
    le_csSup bd ⟨s,hs,rfl⟩
  obtain ⟨p,hp,hpos⟩ := pos
  have mp : 0 < M := (div_pos hpos (ker_pos hp.1 (hp.2.trans_lt
    (ht.2.trans_lt hl)))).trans_le (le p hp)
  let B := moment t (Q t) (D X Y)
  let Z := ∫ s in (0:ℝ)..t, charge X Y t s
  have bp : 0 < B := q_positive X Y hl ht
  obtain ⟨int,lt⟩ := bound t ht
  have ub : M ≤ M*Z/B := by
    refine csSup_le ⟨_,p,hp,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    change T.k x/ker x ≤ _
    rw [le_div_iff₀ bp,mul_comm _ B]
    unfold B Z
    rw [← eliminated T hm hl ht hx k v kt vt,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le
      ((igk T hm ht).continuousOn_mul (cp X Y t x).continuousOn) (int.const_mul _) ?_
    intro s hs
    have hc := Ioo_subset_Icc_self hs
    have hi := Ioo_subset_Ioc_self hs
    have hn := gain_nonneg X Y s ⟨hs.1,hs.2.trans_le ht.2⟩
    have h₁ := mul_le_mul_of_nonneg_right (projected_le X Y hl ht hx hc)
      (mul_nonneg hn (nn s hi))
    have h₂ := (div_le_iff₀ (ker_pos hs.1 (hs.2.trans_le ht.2 |>.trans hl))).mp (le s hi)
    have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hn)
      (tail_nonneg X Y hl ht hc)
    exact h₁.trans (h₃.trans_eq (by unfold charge; ring))
  exact (not_lt_of_ge ((le_div_iff₀ bp).mp ub)) (mul_lt_mul_of_pos_left lt mp)

end Chord

end FullOrbit
