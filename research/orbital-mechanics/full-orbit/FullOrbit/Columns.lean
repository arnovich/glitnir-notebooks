import FullOrbit.Pivots

/-! Derivatives of the three normalized columns. -/
noncomputable section
namespace FullOrbit.Basis
open Set Real

variable {L x : ℝ} {A : Field L} (B : Basis A) (K : Test A)

private lemma ratio {p q : ℝ → ℝ} {r s a b : ℝ}
    (hp : HasDerivAt p (a * p x + b * r) x)
    (hq : HasDerivAt q (a * q x + b * s) x) (h : q x ≠ 0) :
    HasDerivAt (fun z => p z / q z) (b * (r - p x / q x * s) / q x) x := by
  convert hp.div hq h using 1
  field_simp
  ring

lemma ca : ContinuousOn (B.α K) (Ioc 0 L) :=
  (K.ck.mono Ioc_subset_Icc_self).div (B.T.ck.mono Ioc_subset_Icc_self) B.tne

lemma cu : ContinuousOn (B.u K) (Ioc 0 L) :=
  (K.cv.mono Ioc_subset_Icc_self).sub ((B.ca K).mul (B.T.cv.mono Ioc_subset_Icc_self))

lemma cb : ContinuousOn (B.β K) (Ioc 0 L) := (B.cu K).div (B.cu B.U) B.une

lemma cV : ContinuousOn (B.v K) (Ioc 0 L) :=
  (K.cj.mono Ioc_subset_Icc_self).sub ((B.ca K).mul (B.T.cj.mono Ioc_subset_Icc_self))

lemma cg : ContinuousOn (B.g K) (Ioc 0 L) :=
  (B.cV K).sub ((B.cb K).mul (B.cV B.U))

lemma cγ : ContinuousOn (B.γ K) (Ioc 0 L) := (B.cg K).div (B.cg B.V) B.gne

lemma da (hx : x ∈ Ioo 0 L) :
    HasDerivAt (B.α K) (B.u K x / B.T.k x) x := by
  have h := B.tne x (Ioo_subset_Ioc_self hx)
  convert (K.dk x hx).div (B.T.dk x hx) h using 1
  · rfl
  unfold u α
  field_simp

lemma du (hx : x ∈ Ioo 0 L) :
    HasDerivAt (B.u K) (-(B.T.v x / B.T.k x) * B.u K x + 1 * B.v K x) x := by
  have h := B.tne x (Ioo_subset_Ioc_self hx)
  convert (K.dv x hx).sub ((B.da K hx).mul (B.T.dv x hx)) using 1
  · rfl
  unfold v u α
  field_simp
  ring

lemma db (hx : x ∈ Ioo 0 L) :
    HasDerivAt (B.β K) (1 * B.g K x / B.u B.U x) x :=
  ratio (B.du K hx) (B.du B.U hx) (B.une x (Ioo_subset_Ioc_self hx))

lemma dv (hx : x ∈ Ioo 0 L) :
    HasDerivAt (B.v K)
      ((A.f x - B.T.j x / B.T.k x) * B.u K x + A.d x * B.w K x) x := by
  have h := B.tne x (Ioo_subset_Ioc_self hx)
  convert (K.dj x hx).sub ((B.da K hx).mul (B.T.dj x hx)) using 1
  · rfl
  unfold w u α
  field_simp
  ring

lemma dg (hx : x ∈ Ioo 0 L) :
    HasDerivAt (B.g K) (-(B.v B.U x / B.u B.U x) * B.g K x + A.d x * B.j K x) x := by
  have h := B.une x (Ioo_subset_Ioc_self hx)
  convert (B.dv K hx).sub ((B.db K hx).mul (B.dv B.U hx)) using 1
  · rfl
  unfold g j β
  field_simp
  ring

lemma dγ (hx : x ∈ Ioo 0 L) :
    HasDerivAt (B.γ K) (A.d x * B.last K x / B.g B.V x) x :=
  ratio (B.dg K hx) (B.dg B.V hx) (B.gne x (Ioo_subset_Ioc_self hx))

end FullOrbit.Basis
