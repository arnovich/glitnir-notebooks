import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rectangular array of coefficients, indexed in mixed radix.
In each variable the monomials have the form t^i (1-t)^(d-i). -/
namespace FullOrbit.Pack

structure Dim where
  x : ℕ
  y : ℕ
  z : ℕ
deriving Repr, DecidableEq

instance : Zero Dim := ⟨⟨0,0,0⟩⟩
instance : Add Dim := ⟨fun p q => ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩⟩
instance : LE Dim := ⟨fun p q => p.x ≤ q.x ∧ p.y ≤ q.y ∧ p.z ≤ q.z⟩
instance : Sub Dim := ⟨fun p q => ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩⟩
instance : Max Dim := ⟨fun p q => ⟨max p.x q.x,max p.y q.y,max p.z q.z⟩⟩

namespace Dim
variable {p q a b : Dim}

@[ext] lemma ext (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; congr

lemma add_le (ha : a ≤ p) (hb : b ≤ q) : a+b ≤ p+q :=
  ⟨Nat.add_le_add ha.1 hb.1,Nat.add_le_add ha.2.1 hb.2.1,Nat.add_le_add ha.2.2 hb.2.2⟩

lemma le_left (a b : Dim) : a ≤ max a b :=
  ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _⟩
lemma le_right (a b : Dim) : b ≤ max a b :=
  ⟨le_max_right _ _,le_max_right _ _,le_max_right _ _⟩

lemma up (h : a ≤ p) : a + (p-a) = p :=
  ext (Nat.add_sub_of_le h.1) (Nat.add_sub_of_le h.2.1) (Nat.add_sub_of_le h.2.2)

def index (d i : Dim) := i.x + (d.x+1)*(i.y+(d.y+1)*i.z)
def size (d : Dim) := (d.x+1)*((d.y+1)*(d.z+1))

lemma index_add (d a b : Dim) : d.index (a+b) = d.index a + d.index b := by
  change a.x+b.x + (d.x+1)*(a.y+b.y+(d.y+1)*(a.z+b.z)) = _
  unfold index
  ring

private lemma below {x X y Y : ℕ} (a : x ≤ X) (b : y < Y) :
    x + (X+1)*y < (X+1)*Y := by
  have := Nat.mul_le_mul_left (X+1) b
  rw [Nat.mul_succ] at this
  omega

lemma lt (h : a ≤ p) : p.index a < p.size :=
  below h.1 (below h.2.1 (Nat.lt_succ_of_le h.2.2))

private lemma decode {x X u y v : ℕ} (a : x ≤ X) (b : y ≤ X)
    (e : x+(X+1)*u = y+(X+1)*v) : x = y ∧ u = v := by
  have h := congrArg (fun t => t % (X+1)) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le a),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le b)] at h
  subst y
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel e)⟩

lemma inj (ha : a ≤ p) (hb : b ≤ p) (e : p.index a = p.index b) : a = b := by
  obtain ⟨x,h⟩ := decode ha.1 hb.1 e
  obtain ⟨y,z⟩ := decode ha.2.1 hb.2.1 h
  exact ext x y z

end Dim

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : x ∈ Set.Icc (0:ℝ) 1
  hy : y ∈ Set.Icc (0:ℝ) 1
  hz : z ∈ Set.Icc (0:ℝ) 1

noncomputable section
namespace Point

def term (x : ℝ) (d i : ℕ) := x^i * (1-x)^(d-i)
def val (t : Point) (d i : Dim) :=
  term t.x d.x i.x * term t.y d.y i.y * term t.z d.z i.z

private lemma term_add (x : ℝ) {a b p q : ℕ} (h : a ≤ p) (e : b ≤ q) :
    term x (p+q) (a+b) = term x p a * term x q b := by
  simp only [term,show p+q-(a+b) = (p-a)+(q-b) by omega,pow_add]
  ring

lemma mul (t : Point) {a b p q : Dim} (h : a ≤ p) (e : b ≤ q) :
    t.val (p+q) (a+b) = t.val p a * t.val q b := by
  change term _ (p.x+q.x) (a.x+b.x) * term _ (p.y+q.y) (a.y+b.y) *
    term _ (p.z+q.z) (a.z+b.z) = _
  rw [term_add _ h.1 e.1,term_add _ h.2.1 e.2.1,term_add _ h.2.2 e.2.2]
  unfold val
  ring

lemma nn (t : Point) (d i : Dim) : 0 ≤ t.val d i := by
  have pos (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (u v : ℕ) : 0 ≤ term x u v :=
    mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  exact mul_nonneg (mul_nonneg (pos _ t.hx _ _) (pos _ t.hy _ _)) (pos _ t.hz _ _)

lemma positive (t : Point) (d : Dim) : ∃ i ≤ d, 0 < t.val d i := by
  have pos (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (u : ℕ) : ∃ v ≤ u, 0 < term x u v := by
    rcases hx.1.eq_or_lt with he|he
    · exact ⟨0,Nat.zero_le _,by simp [term,← he]⟩
    exact ⟨u,le_rfl,by simp [term,pow_pos he]⟩
  obtain ⟨a,ha,pa⟩ := pos _ t.hx d.x
  obtain ⟨b,hb,pb⟩ := pos _ t.hy d.y
  obtain ⟨c,hc,pc⟩ := pos _ t.hz d.z
  exact ⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,mul_pos (mul_pos pa pb) pc⟩

end Point
end
end FullOrbit.Pack
