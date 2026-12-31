import Mathlib.Analysis.Calculus.LocalExtr.Basic
import FullOrbit.Separation
import FullOrbit.Solve
import FullOrbit.VolterraBack
import FullOrbit.VolterraFirst
import FullOrbit.VolterraClamp

/-! Initial and terminal determinants from the two scalar inequalities. -/
noncomputable section
namespace FullOrbit
open Set Real Filter

variable {L t : ℝ} {X Y : Arc L} {A : Field L}

private lemma starts_up (T : Test A) (ht : t ∈ Ioc 0 L)
    (k : T.k 0 = 0) (v : T.v 0 = 0) (j : 0 < T.j 0) :
    ∃ d ∈ Ioc 0 t, ∀ s ∈ Ioc 0 d, 0 < T.k s := by
  let f := fun s => T.j s - A.c s * T.k s
  have cf : ContinuousOn f (Icc 0 L) := T.cj.sub (A.cc.mul T.ck)
  have p : 0 < f 0 := by simpa [f,k] using j
  obtain ⟨ε,hε,he⟩ := Metric.continuousWithinAt_iff.mp
    (cf 0 (left_mem_Icc.mpr (ht.1.le.trans ht.2))) _ p
  let d := min t (ε/2)
  have hd : d ∈ Ioc 0 t := ⟨lt_min ht.1 (by positivity), min_le_left _ _⟩
  have sub : Icc 0 d ⊆ Icc 0 L := Icc_subset_Icc_right (hd.2.trans ht.2)
  have inn : Ioo 0 d ⊆ Ioo 0 L := Ioo_subset_Ioo_right (hd.2.trans ht.2)
  have hf (s : ℝ) (hs : s ∈ Ioo 0 d) : 0 < f s := by
    have h₀ : dist s 0 < ε := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]
      exact hs.2.trans_le ((min_le_right _ _).trans (by linarith))
    have h := he (sub (Ioo_subset_Icc_self hs)) h₀
    rw [Real.dist_eq,abs_lt] at h
    linarith [h.1]
  have mv : StrictMonoOn T.v (Icc 0 d) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := f) (convex_Icc 0 d) (T.cv.mono sub)
    · rw [interior_Icc]
      exact fun _ hs => (T.dv _ (inn hs)).hasDerivWithinAt
    rwa [interior_Icc]
  have mk : StrictMonoOn T.k (Icc 0 d) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := T.v) (convex_Icc 0 d) (T.ck.mono sub)
    · rw [interior_Icc]
      exact fun _ hs => (T.dk _ (inn hs)).hasDerivWithinAt
    rw [interior_Icc]
    intro s hs
    exact v ▸ mv (left_mem_Icc.mpr hd.1.le) (Ioo_subset_Icc_self hs) hs.1
  refine ⟨d,hd,?_⟩
  intro s hs
  exact k ▸ mk (left_mem_Icc.mpr hd.1.le) (Ioc_subset_Icc_self hs) hs.1

private lemma first_contact (T : Test A) (ht : t ∈ Ioc 0 L)
    (k : T.k 0 = 0) (v : T.v 0 = 0) (j : 0 < T.j 0)
    (kt : T.k t = 0) (vt : T.v t = 0)
    (U : Test A) (uk : U.k 0 = 0) (uv : U.v 0 = 0)
    (uj : U.j 0 = 0) (up : ∀ s ∈ Ioc 0 L, 0 < U.k s) :
    ∃ V : Test A, ∃ x ∈ Ioc 0 L, V.k 0 = 0 ∧ V.v 0 = 0 ∧ 0 < V.j 0 ∧
      V.k x = 0 ∧ V.v x = 0 ∧ ∀ s ∈ Ioc 0 x, 0 ≤ V.k s := by
  by_cases hn : ∀ s ∈ Ioc 0 t, 0 ≤ T.k s
  · exact ⟨T,t,ht,k,v,j,kt,vt,hn⟩
  push Not at hn
  obtain ⟨z,hz,hneg⟩ := hn
  obtain ⟨d,hd,hpos⟩ := starts_up T ht k v j
  have dz : d < z := by
    by_contra! h
    exact hneg.not_ge (hpos z ⟨hz.1,h⟩).le
  have sub : Icc d t ⊆ Icc 0 L := Icc_subset_Icc hd.1.le ht.2
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd.2)
    ((T.ck.mono sub).div (U.ck.mono sub)
      (fun s hs => (up s ⟨hd.1.trans_le hs.1,hs.2.trans ht.2⟩).ne'))
  let a := T.k x / U.k x
  have ha : a < 0 := (hmin (show z ∈ Icc d t from ⟨dz.le,hz.2⟩)).trans_lt
    (div_neg_of_neg_of_pos hneg (up z ⟨hz.1,hz.2.trans ht.2⟩))
  let V := T.remove a U
  have xl : x ∈ Ioc 0 L := ⟨hd.1.trans_le hx.1,hx.2.trans ht.2⟩
  have kv : V.k x = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (up x xl).ne').symm
  have xt : x < t := by
    apply lt_of_le_of_ne hx.2
    intro he
    simp [a,he,kt] at ha
  have good (s : ℝ) (hs : s ∈ Ioc 0 t) : 0 ≤ V.k s := by
    have hu := up s ⟨hs.1,hs.2.trans ht.2⟩
    change 0 ≤ T.k s - a*U.k s
    apply sub_nonneg.mpr
    rcases le_total d s with he|he
    · exact (le_div_iff₀ hu).mp (hmin (show s ∈ Icc d t from ⟨he,hs.2⟩))
    exact (mul_nonpos_of_nonpos_of_nonneg ha.le hu.le).trans (hpos s ⟨hs.1,he⟩).le
  have localMin : IsLocalMin V.k x := by
    filter_upwards [Ioo_mem_nhds xl.1 xt] with s hs
    rw [kv]
    exact good s (Ioo_subset_Ioc_self hs)
  refine ⟨V,x,xl,by simp [V,Test.remove,k,uk],by simp [V,Test.remove,v,uv],
    by simpa [V,Test.remove,uj] using j,kv,
    localMin.hasDerivAt_eq_zero (V.dk _ ⟨xl.1,xt.trans_le ht.2⟩),?_⟩
  exact fun s hs => good s ⟨hs.1,hs.2.trans hx.2⟩

private lemma vanish_velocity (T : Test A) (ht : t ∈ Ioc 0 L)
    (flat : ∀ s ∈ Icc 0 t, T.k s = 0) : T.v 0 = 0 := by
  have hz : EqOn T.v (fun _ => 0) (Ioo 0 t) := by
    intro s hs
    have d : HasDerivAt T.k 0 s :=
      (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
          (fun y hy => flat _ (Ioo_subset_Icc_self hy)))
    exact (T.dk s ⟨hs.1,hs.2.trans_le ht.2⟩).unique d
  have hc : (0:ℝ) ∈ closure (Ioo 0 t) := by
    rw [closure_Ioo ht.1.ne]
    exact left_mem_Icc.mpr ht.1.le
  have sub : Ioo 0 t ⊆ Icc 0 L :=
    fun _ hs => ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have ct := (T.cv 0 (left_mem_Icc.mpr (ht.1.le.trans ht.2))).mono sub
  exact le_antisymm (ContinuousWithinAt.closure_le hc ct continuousWithinAt_const
    (fun s hs => (hz hs).le))
    (ContinuousWithinAt.closure_le hc continuousWithinAt_const ct (fun s hs => (hz hs).ge))

def ClampExcluded (X Y : Arc L) : Prop :=
  ∀ (T : Test (field X Y)) (t : ℝ), t ∈ Ioc 0 L →
    T.k 0 = 0 → T.v 0 = 0 → 0 < T.j 0 → T.k t = 0 → T.v t = 0 →
    (∀ s ∈ Ioc 0 t, 0 ≤ T.k s) → False

private lemma no_positive
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (p : TripleBound X Y) (q : ClampExcluded X Y)
    (T : Test (field X Y)) (ht : t ∈ Ioc 0 L)
    (k : T.k 0 = 0) (v : T.v 0 = 0) (j : 0 < T.j 0)
    (kt : T.k t = 0) (vt : T.v t = 0) : False := by
  obtain ⟨U,uk,uv,uj,ub⟩ := (field X Y).solve X.ht 0 0 0 1
  have up (s : ℝ) (hs : s ∈ Ioc 0 L) : 0 < U.k s := by
    simpa only [one_mul] using U.triple_positive hm p uk uv uj 1 (by simp [ub]) hs
  obtain ⟨V,x,hx,vk,vv,vj,vx,vy,nn⟩ := first_contact T ht k v j kt vt U uk uv uj up
  exact q V x hx vk vv vj vx vy nn

theorem separated_of_no_clamp (h : L < 2 * π)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (p : TripleBound X Y) (q : ClampExcluded X Y) :
    Separated (field X Y) := by
  constructor
  · intro T k v j t ht kt
    by_contra hb
    have hh := T.triple_positive hm p k v j T.b (mul_self_pos.mpr hb) ht
    simp [kt] at hh
  · intro T k v t ht kt vt
    rcases lt_trichotomy (T.j 0) 0 with lo|eq|hi
    · exfalso
      apply no_positive hm p q (T.remove 2 T) ht
      · simp [Test.remove,k]
      · simp [Test.remove,v]
      · change 0 < T.j 0 - 2*T.j 0
        linarith
      · simp [Test.remove,kt]
      · simp [Test.remove,vt]
    · exact eq
    exact (no_positive hm p q T ht k v hi kt vt).elim
  · intro T k t ht kt vt jt
    have hb : T.b = 0 := by
      by_contra ne
      have hh := T.terminal ht hm kt vt jt T.b (mul_self_nonneg _)
        0 (left_mem_Icc.mpr ht.1.le)
      rw [k,mul_zero] at hh
      exact (neg_lt_zero.mpr (mul_pos (mul_self_pos.mpr ne)
        (reverse_pos X Y h ht))).not_ge hh
    exact vanish_velocity T ht (T.zero_terminal ht hm kt vt jt hb)
  intro T b t ht kt vt jt
  exact T.zero_terminal ht hm kt vt jt b 0 (left_mem_Icc.mpr ht.1.le)

/-- The two scalar tests on prefixes imply all four determinant conditions. -/
theorem separated_of_bounds (h : L < 2 * π)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (p : TripleBound X Y) (q : DoubleBound X Y) :
    Separated (field X Y) := by
  apply separated_of_no_clamp h hm p
  intro T t ht k v j kt vt nn
  obtain ⟨d,hd,hpos⟩ := starts_up T ht k v j
  exact Chord.no_clamp T hm h ht q k v kt vt nn ⟨d,hd,hpos d ⟨hd.1,le_rfl⟩⟩

end FullOrbit
