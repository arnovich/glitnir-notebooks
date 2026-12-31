import FullOrbit.Separation

/-!
# Elimination and Rolle's theorem

Eliminate k, then v, then j at each angle. At each step we divide by
the first remaining column, and differentiate only on the open interval.
-/
noncomputable section
namespace FullOrbit
open Set Real

variable {L x y : ℝ} {A : Field L}

structure Basis (A : Field L) where
  T : Test A
  U : Test A
  V : Test A
  tk : T.k 0 = 0
  tv : T.v 0 = 0
  tj : T.j 0 = 0
  tb : T.b = 1
  uk : U.k 0 = 0
  uv : U.v 0 = 0
  uj : U.j 0 = 1
  vk : V.k 0 = 0
  vv : V.v 0 = 1
  sep : Separated A

namespace Basis
variable (B : Basis A) (K : Test A)

def α (s : ℝ) := K.k s / B.T.k s
def u (s : ℝ) := K.v s - B.α K s * B.T.v s
def v (s : ℝ) := K.j s - B.α K s * B.T.j s
def w (s : ℝ) := K.b - B.α K s * B.T.b
def β (s : ℝ) := B.u K s / B.u B.U s
def g (s : ℝ) := B.v K s - B.β K s * B.v B.U s
def j (s : ℝ) := B.w K s - B.β K s * B.w B.U s
def γ (s : ℝ) := B.g K s / B.g B.V s
def last (s : ℝ) := B.j K s - B.γ K s * B.j B.V s

lemma tne (s : ℝ) (hs : s ∈ Ioc 0 L) : B.T.k s ≠ 0 := by
  intro h
  exact one_ne_zero (B.tb.symm.trans (B.sep.first _ B.tk B.tv B.tj s hs h))

def first (s : ℝ) := K.remove (B.α K s) B.T
def second (s : ℝ) := (B.first K s).remove (B.β K s) (B.first B.U s)
def third (s : ℝ) := (B.second K s).remove (B.γ K s) (B.second B.V s)

lemma fk (hs : x ∈ Ioc 0 L) : (B.first K x).k x = 0 :=
  sub_eq_zero.mpr (div_mul_cancel₀ _ (B.tne x hs)).symm

lemma une (s : ℝ) (hs : s ∈ Ioc 0 L) : B.u B.U s ≠ 0 := by
  intro h
  have hh := B.sep.second (B.first B.U s) (by simp [first,Test.remove,B.uk,B.tk])
    (by simp [first,Test.remove,B.uv,B.tv]) s hs (B.fk _ hs) h
  simp [first,Test.remove,B.uj,B.tj] at hh

lemma sk (hs : x ∈ Ioc 0 L) : (B.second K x).k x = 0 := by
  change (B.first K x).k x - _ * (B.first B.U x).k x = 0
  rw [B.fk K hs,B.fk B.U hs,mul_zero,sub_zero]

lemma sv (hs : x ∈ Ioc 0 L) : (B.second K x).v x = 0 :=
  sub_eq_zero.mpr (div_mul_cancel₀ _ (B.une x hs)).symm

lemma gne (s : ℝ) (hs : s ∈ Ioc 0 L) : B.g B.V s ≠ 0 := by
  intro h
  have hh := B.sep.third (B.second B.V s)
    (by simp [second,first,Test.remove,B.tk,B.uk,B.vk]) s hs (B.sk _ hs) (B.sv _ hs) h
  simp [second,first,Test.remove,B.tv,B.uv,B.vv] at hh

lemma final (hs : x ∈ Ioc 0 L) (h : B.last K x = 0) : K.k 0 = 0 := by
  have hk : (B.third K x).k x = 0 := by
    change (B.second K x).k x - _ * (B.second B.V x).k x = 0
    rw [B.sk K hs,B.sk B.V hs,mul_zero,sub_zero]
  have hv : (B.third K x).v x = 0 := by
    change (B.second K x).v x - _ * (B.second B.V x).v x = 0
    rw [B.sv K hs,B.sv B.V hs,mul_zero,sub_zero]
  have hj : (B.third K x).j x = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (B.gne x hs)).symm
  have hh := B.sep.fourth (B.third K x) h x hs hk hv hj
  simpa [third,second,first,Test.remove,B.tk,B.uk,B.vk] using hh

end Basis
end FullOrbit
