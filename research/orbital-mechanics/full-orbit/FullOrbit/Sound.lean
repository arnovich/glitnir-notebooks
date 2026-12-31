import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import FullOrbit.Pack
import FullOrbit.Shape

/-! Each arithmetic operation carries a proof of its multidegree, the
integer encoding and an upper bound on the sum of absolute coefficients.
The witness is a finite family of terms. Equal powers are grouped only
in the proof of the final test. -/

namespace FullOrbit.Pack
open Finset

structure Grid where
  shape : Dim
  k : ℕ

def Grid.place (G : Grid) (a : Dim) : ℤ := (base G.k : ℤ)^(G.shape.index a)

structure Code where
  d : Dim
  bound : ℕ
  value : ℤ

def Sound (G : Grid) (t : Point) (p : Code) (x : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → Dim) (c : I → ℤ),
    (∀ i, a i ≤ p.d) ∧ (∑ i, |c i|) ≤ (p.bound : ℤ) ∧
    (∑ i, c i * G.place (a i)) = p.value ∧
    (∑ i, (c i : ℝ) * t.val p.d (a i)) = x

namespace Code
def atom (G : Grid) (d a : Dim) (c : ℕ) : Code := ⟨d,c,c*G.place a⟩
def plus (p q : Code) : Code := ⟨p.d,p.bound+q.bound,p.value+q.value⟩
def neg (p : Code) : Code := ⟨p.d,p.bound,-p.value⟩
def times (p q : Code) : Code := ⟨p.d+q.d,p.bound*q.bound,p.value*q.value⟩
def const (c : ℕ) : Code := ⟨0,c,c⟩
end Code

namespace Sound

variable {G : Grid} {t : Point} {x y : ℝ} {p q : Code}

lemma atom (G : Grid) (t : Point) {d a : Dim} (c : ℕ) (h : a ≤ d) :
    Sound G t (Code.atom G d a c) (c * t.val d a) := by
  refine ⟨Unit,inferInstance,fun _ => a,fun _ => (c:ℤ),fun _ => h,?_,?_,?_⟩ <;>
    simp [Code.atom]

lemma const (G : Grid) (t : Point) (c : ℕ) :
    Sound G t (Code.const c) c := by
  have hp := atom G t c (show (0:Dim) ≤ 0 from ⟨le_rfl,le_rfl,le_rfl⟩)
  have he : G.place 0 = 1 := by
    change (_:ℤ) ^ (0 + _*(0+_*0)) = _
    simp
  have hv : t.val 0 0 = 1 := by
    change Point.term _ 0 0 * Point.term _ 0 0 * Point.term _ 0 0 = _
    simp [Point.term]
  simpa only [Code.atom,Code.const,he,hv,mul_one] using hp

lemma plus (hp : Sound G t p x) (hq : Sound G t q y) (h : p.d = q.d) :
    Sound G t (p.plus q) (x+y) := by
  obtain ⟨I,_,a,c,ha,hc,he,hv⟩ := hp
  obtain ⟨J,_,b,f,hb,hf,hg,hw⟩ := hq
  refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim c f,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact ha i
    change b j ≤ p.d
    rw [h]
    exact hb j
  · simpa [Code.plus,Fintype.sum_sum_type] using add_le_add hc hf
  · simp [Code.plus,Fintype.sum_sum_type,he,hg]
  rw [← h] at hw
  simp [Code.plus,Fintype.sum_sum_type,hv,hw]

lemma neg (hp : Sound G t p x) : Sound G t p.neg (-x) := by
  obtain ⟨I,_,a,c,ha,hc,he,hv⟩ := hp
  refine ⟨I,inferInstance,a,fun i => -c i,ha,?_,?_,?_⟩ <;>
    simp [Code.neg,hc,he,hv,sum_neg_distrib]

lemma times (hp : Sound G t p x) (hq : Sound G t q y) :
    Sound G t (p.times q) (x*y) := by
  obtain ⟨I,_,a,c,ha,hc,he,hv⟩ := hp
  obtain ⟨J,_,b,f,hb,hf,hg,hw⟩ := hq
  refine ⟨I × J,inferInstance,fun i => a i.1+b i.2,fun i => c i.1*f i.2,
    fun i => Dim.add_le (ha _) (hb _),?_,?_,?_⟩
  · have hh := mul_le_mul hc hf (sum_nonneg (fun _ _ => abs_nonneg _)) (Int.natCast_nonneg _)
    simpa [Code.times,Fintype.sum_prod_type,abs_mul,Finset.sum_mul_sum] using hh
  · simp only [Code.times,Fintype.sum_prod_type,← he,← hg,Finset.sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [Grid.place,Dim.index_add,pow_add,Grid.place,Grid.place]
    ring
  simp only [Code.times,Fintype.sum_prod_type,← hv,← hw,Finset.sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul,t.mul (ha _) (hb _)]
  ring

end Sound
end FullOrbit.Pack
