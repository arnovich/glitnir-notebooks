import FullOrbit.Rolle

/-!
# Interpolation at three ordered nodes

Repeated locations prescribe one more vanishing derivative each time.
All the solutions constructed here have k(0) = 1.
-/
noncomputable section
namespace FullOrbit
open Set

variable {L x y z : ℝ} {A : Field L}

namespace Test

def at₂ (x y : ℝ) (K : Test A) := if x = y then K.v x else K.k y

def at₃ (x y z : ℝ) (K : Test A) :=
  if x = z then K.j x else if y = z then K.v y else K.k z

lemma at₂_remove (K U : Test A) (a : ℝ) :
    at₂ x y (K.remove a U) = at₂ x y K - a * at₂ x y U := by
  unfold at₂
  split <;> rfl

lemma at₃_remove (K U : Test A) (a : ℝ) :
    at₃ x y z (K.remove a U) = at₃ x y z K - a * at₃ x y z U := by
  unfold at₃
  split_ifs <;> rfl

lemma roots₂ {K : Test A} (h : K.k x = 0) (e : at₂ x y K = 0) :
    K.k y = 0 ∧ (x = y → K.v x = 0) := by
  unfold at₂ at e
  split at e <;> grind

lemma roots₃ {K : Test A} (b : x ≤ y) (c : y ≤ z) (h : K.k x = 0)
    (e : at₂ x y K = 0) (f : at₃ x y z K = 0) :
    K.k z = 0 ∧ (y = z → K.v y = 0) ∧ (x = z → K.j x = 0) := by
  obtain ⟨_,_⟩ := roots₂ h e
  unfold at₃ at f
  split_ifs at f <;> grind

end Test

open Test

theorem Separated.interpolate (H : Separated A)
    (a : 0 < x) (b : x ≤ y) (c : y ≤ z) (l : z ≤ L) :
    ∃ K : Test A, K.k 0 = 1 ∧ K.k x = 0 ∧ K.k y = 0 ∧ K.k z = 0 ∧
      (x = y → K.v x = 0) ∧ (y = z → K.v y = 0) ∧ (x = z → K.j x = 0) := by
  have hl : 0 ≤ L := a.le.trans (b.trans (c.trans l))
  obtain ⟨B⟩ := H.basis hl
  have hi : x ∈ Ioc 0 L := ⟨a,b.trans (c.trans l)⟩
  let U := B.first B.U x
  have uk : U.k 0 = 0 := by simp [U,Basis.first,remove,B.uk,B.tk]
  have uv : U.v 0 = 0 := by simp [U,Basis.first,remove,B.uv,B.tv]
  have uj : U.j 0 = 1 := by simp [U,Basis.first,remove,B.uj,B.tj]
  have ux : U.k x = 0 := B.fk _ hi
  have un : at₂ x y U ≠ 0 := by
    intro e
    obtain ⟨uy,h⟩ := roots₂ ux e
    exact one_ne_zero (uj.symm.trans (B.two_initial U a b (c.trans l) uk uv ux uy h))
  let P (K : Test A) := (B.first K x).remove (at₂ x y (B.first K x) / at₂ x y U) U
  have px (K : Test A) : (P K).k x = 0 := by
    change (B.first K x).k x - _ * U.k x = 0
    rw [B.fk _ hi,ux,mul_zero,sub_zero]
  have pe (K : Test A) : at₂ x y (P K) = 0 := by
    unfold P
    rw [at₂_remove,div_mul_cancel₀ _ un,sub_self]
  have pk (K : Test A) : (P K).k 0 = K.k 0 := by
    simp [P,Basis.first,remove,uk,B.tk]
  let V := P B.V
  have vk : V.k 0 = 0 := (pk _).trans B.vk
  have vv : V.v 0 = 1 := by simp [V,P,Basis.first,remove,uv,B.tv,B.vv]
  have vn : at₃ x y z V ≠ 0 := by
    intro e
    obtain ⟨vy,h⟩ := roots₂ (px _) (pe B.V)
    obtain ⟨vz,h₁,h₂⟩ := roots₃ b c (px _) (pe _) e
    exact one_ne_zero (vv.symm.trans (B.three_initial V a b c l vk (px _) vy vz h h₁ h₂))
  obtain ⟨W,wk,_⟩ := A.solve hl 1 0 0 0
  let K := (P W).remove (at₃ x y z (P W) / at₃ x y z V) V
  have kk : K.k 0 = 1 := by simp [K,remove,pk,wk,vk]
  have kx : K.k x = 0 := by simp [K,remove,V,px]
  have ke : at₂ x y K = 0 := by simp [K,at₂_remove,pe,V]
  have kf : at₃ x y z K = 0 := by
    unfold K
    rw [at₃_remove,div_mul_cancel₀ _ vn,sub_self]
  obtain ⟨ky,h⟩ := roots₂ kx ke
  obtain ⟨kz,h₁,h₂⟩ := roots₃ b c kx ke kf
  exact ⟨K,kk,kx,ky,kz,h,h₁,h₂⟩

end FullOrbit
