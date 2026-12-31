import HalfOrbit.Coefficients
import HalfOrbit.Green
import HalfOrbit.Linear

/-!
# Positive response and positive determinant

A Wronskian identity converts each required sign to a weighted integral.
The first kernel runs forward from the observation time. The second runs
backward from the terminal time. A homogeneous terminal basis supplies the
first kernel without a new initial value theorem.
-/

noncomputable section
namespace HalfOrbit
open Set Real intervalIntegral

namespace Green

variable {T s : ℝ} {A C v H D U W : ℝ → ℝ}

private lemma budget (b : Bounds T A C v) (hs : s ∈ Ico 0 T) :
    (∫ t in s..T, v t) ≤ 2 / √3 := by
  have before := b.cv.mono (Icc_subset_Icc_right hs.2.le)
  have after := b.cv.mono (Icc_subset_Icc_left hs.1)
  have eq := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (before.intervalIntegrable_of_Icc hs.1) (after.intervalIntegrable_of_Icc hs.2.le)
  have nn := integral_nonneg (μ := MeasureTheory.volume) hs.1 (f := v)
    (fun t ht => b.v0 t (Icc_subset_Icc_right hs.2.le ht))
  linarith [b.vint]

/-- The area under a weighted homogeneous solution is a change in determinant. -/
lemma determinant {k : ℝ} (b : Bounds T A C v) (h : Adjoint T A C 0 H D)
    (u : Adjoint T A C k U W) (hs : s ∈ Ico 0 T) :
    k * (∫ t in s..T, C t * H t) =
      (H T * W T - D T * U T) - (H s * W s - D s * U s) := by
  let L := fun t => H t * W t - D t * U t
  have sub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have cl : ContinuousOn L (Icc s T) := ((h.cw.mul u.cp).sub (h.cp.mul u.cw)).mono sub
  have ci : ContinuousOn (fun t => k * (C t * H t)) (Icc s T) :=
    (continuousOn_const.mul (b.cc.mul h.cw)).mono sub
  have dl (t : ℝ) (ht : t ∈ Ioo s T) : HasDerivAt L (k * (C t * H t)) t := by
    have hu := Ioo_subset_Ioo_left hs.1 ht
    convert ((h.dw t hu).mul (u.dp t hu)).sub ((h.dp t hu).mul (u.dw t hu)) using 1
    ring
  rw [← integral_const_mul]
  exact integral_eq_sub_of_hasDerivAt_of_le hs.2.le cl dl (ci.intervalIntegrable_of_Icc hs.2.le)

private lemma basis (b : Bounds T A C v) (h : Adjoint T A C 0 H D)
    (hT : H T = 0) (dT : D T = -1) (hs : s ∈ Ico 0 T) :
    ∃ V P, Adjoint T A C 0 V P ∧ V s = 0 ∧ P s = 1 := by
  have ba (t : ℝ) (ht : t ∈ Icc 0 T) : |A t| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [b.lo t ht,b.hi t ht,b.cle t ht]
  obtain ⟨V,P,vT,pT,cv,cp,dv,dp⟩ := linear_exists b.time.1 b.ca
    (C := fun _ => 0) continuousOn_const ba (fun _ _ => by norm_num) 1 0
    (by norm_num) (by norm_num)
  have m : Adjoint T A C 0 V P :=
    ⟨cv,cp,dv,fun t ht => by simpa using dp t ht⟩
  have one := determinant b h m hs
  rw [zero_mul,hT,dT,vT,pT] at one
  refine ⟨fun t => H s * V t - V s * H t, fun t => H s * P t - V s * D t,
    ⟨(cv.const_mul _).sub (h.cw.const_mul _), (cp.const_mul _).sub (h.cp.const_mul _),
      ?_,?_⟩,by ring,by linarith⟩
  · intro t ht
    exact ((dv t ht).const_mul _).sub ((h.dw t ht).const_mul _)
  · intro t ht
    convert ((dp t ht).const_mul (H s)).sub ((h.dp t ht).const_mul (V s)) using 1
    ring

private lemma forward (b : Bounds T A C v) (h : Adjoint T A C 0 H D)
    (hs : s ∈ Ico 0 T) (hz : H s = 0) (hd : D s = 1) :
    0 < ∫ t in s..T, C t * H t := by
  have sub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have so : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.1
  exact green_pos hs.2 (by linarith [hs.1,b.time.2]) (h.cw.mono sub)
    (h.cp.mono sub) (b.ca.mono sub) (b.cc.mono sub) (b.cv.mono sub)
    (fun t ht => h.dw t (so ht)) (fun t ht => by simpa using h.dp t (so ht))
    hz (by linarith) (fun t ht => b.lo t (sub ht)) (fun t ht => b.hi t (sub ht))
    (fun t ht => b.cpos t (sub ht)) (fun t ht => b.cle t (sub ht))
    (fun t ht => b.amax t (sub ht)) (fun t ht => b.v0 t (sub ht))
    (fun t ht => b.v2 t (sub ht)) (budget b hs)

private lemma backward (b : Bounds T A C v) (h : Adjoint T A C 0 H D)
    (hs : s ∈ Ico 0 T) (hz : H T = 0) (hd : D T = -1) :
    0 < ∫ t in s..T, C t * H t := by
  have sub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have arc : Arc H D A s T :=
    ⟨h.cw.mono sub,h.cp.mono sub,fun t ht => h.dw t (Ioo_subset_Ioo_left hs.1 ht),
      fun t ht => by simpa using h.dp t (Ioo_subset_Ioo_left hs.1 ht),
      fun t ht => b.lo t (sub ht),
      fun t ht => by linarith [b.hi t (sub ht),b.cle t (sub ht)]⟩
  have hm : MapsTo (fun t => s+T-t) (Icc s T) (Icc 0 T) :=
    fun t ht => sub (by constructor <;> linarith [ht.1,ht.2])
  have ct : ContinuousOn (fun t => s+T-t) (Icc s T) := continuousOn_const.sub continuousOn_id
  have vint : (∫ t in s..T, v (s+T-t)) ≤ 2 / √3 := by
    simpa using budget b hs
  have res := green_pos (C := fun t => C (s+T-t)) (v := fun t => v (s+T-t)) hs.2
    (by linarith [hs.1,b.time.2]) arc.flip.cH arc.flip.cP
    (b.ca.comp ct hm) (b.cc.comp ct hm) (b.cv.comp ct hm)
    arc.flip.dH arc.flip.dP (by simpa using hz) (by simp [hd])
    arc.flip.lo (fun t ht => b.hi _ (hm ht))
    (fun t ht => b.cpos _ (hm ht)) (fun t ht => b.cle _ (hm ht))
    (fun t ht => b.amax _ (hm ht)) (fun t ht => b.v0 _ (hm ht))
    (fun t ht => b.v2 _ (hm ht)) vint
  rw [integral_comp_sub_left (fun t => C t * H t) (s+T),
    add_sub_cancel_right,add_sub_cancel_left] at res
  exact res

end Green

/-- Both the forced response and the oriented determinant are positive at
all times before the terminal observation. -/
theorem green_pair {T : ℝ} {A C v H D U W : ℝ → ℝ} (b : Bounds T A C v)
    (h : Adjoint T A C 0 H D) (u : Adjoint T A C 1 U W)
    (hT : H T = 0) (dT : D T = -1) (uT : U T = 0) (wT : W T = 0)
    (s : ℝ) (hs : s ∈ Ico 0 T) : 0 < U s ∧ 0 < D s * U s - H s * W s := by
  constructor
  · obtain ⟨V,P,m,vs,ps⟩ := Green.basis b h hT dT hs
    have pos := Green.forward b m hs vs ps
    have eq := Green.determinant b m u hs
    rw [uT,wT,vs,ps] at eq
    linarith
  · have pos := Green.backward b h hs hT dT
    have eq := Green.determinant b h u hs
    rw [uT,wT] at eq
    linarith

end HalfOrbit
