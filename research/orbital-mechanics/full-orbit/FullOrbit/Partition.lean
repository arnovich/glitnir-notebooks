import FullOrbit.Expr

/-! A partition tree is a proof plan. The checked predicate inspects all
leaves. A leaf may be discarded only when its bounds exclude the ordering
of the angular lags. -/
namespace FullOrbit.Pack
open Set

def grid (B : Box) (p : E) : Grid :=
  let q := (p.compute ⟨0,0⟩ B).num
  ⟨q.d,q.bound.log2 + 1⟩

def verify (B : Box) (p : E) : Bool :=
  let G := grid B p
  valid G (p.compute G B).num

inductive Tree where
  | leaf
  | skip
  | splitX (n : ℕ) (l r : Tree)
  | splitY (n : ℕ) (l r : Tree)
  | splitZ (n : ℕ) (l r : Tree)

def Tree.ok (p : E × E) : Tree → Box → Bool
  | .leaf,B => verify B p.1 && verify B p.2
  | .skip,B => decide (B.b < B.c ∨ B.b < B.e ∨ (0 < B.e ∧ B.f < B.c))
  | .splitX n l r,B => l.ok p {B with b := n} && r.ok p {B with a := n}
  | .splitY n l r,B => l.ok p {B with d := n} && r.ok p {B with c := n}
  | .splitZ n l r,B => l.ok p {B with f := n} && r.ok p {B with e := n}

theorem certify (p : E × E) (B : Box) (tree : Tree) (h : tree.ok p B = true)
    {x y z : ℝ} (hx : x ∈ Icc ((B.a:ℝ)/1000) ((B.b:ℝ)/1000))
    (hy : y ∈ Icc ((B.c:ℝ)/1000) ((B.d:ℝ)/1000))
    (hz : z ∈ Icc ((B.e:ℝ)/1000) ((B.f:ℝ)/1000))
    (u : y ≤ x) (v : z ≤ x) (w : z = 0 ∨ y ≤ z) :
    0 < E.eval x y z p.1 ∧ 0 < E.eval x y z p.2 := by
  induction tree generalizing B with
  | leaf =>
    rw [Tree.ok,Bool.and_eq_true] at h
    exact ⟨E.correct (grid B p.1) B p.1 hx hy hz h.1,E.correct (grid B p.2) B p.2 hx hy hz h.2⟩
  | skip =>
    rw [Tree.ok,decide_eq_true_eq] at h
    rcases h with a|a|⟨a,b⟩
    · have hbc : (B.b:ℝ) < B.c := by exact_mod_cast a
      linarith [hx.2,hy.1]
    · have hbe : (B.b:ℝ) < B.e := by exact_mod_cast a
      linarith [hx.2,hz.1]
    have he : (0:ℝ) < B.e := by exact_mod_cast a
    have hfc : (B.f:ℝ) < B.c := by exact_mod_cast b
    rcases w with rfl|w <;> linarith [hz.1,hz.2,hy.1]
  | splitX n l r il ir =>
    rw [Tree.ok,Bool.and_eq_true] at h
    rcases le_total x ((n:ℝ)/1000) with a|a
    · exact il _ h.1 ⟨hx.1,a⟩ hy hz
    exact ir _ h.2 ⟨a,hx.2⟩ hy hz
  | splitY n l r il ir =>
    rw [Tree.ok,Bool.and_eq_true] at h
    rcases le_total y ((n:ℝ)/1000) with a|a
    · exact il _ h.1 hx ⟨hy.1,a⟩ hz
    exact ir _ h.2 hx ⟨a,hy.2⟩ hz
  | splitZ n l r il ir =>
    rw [Tree.ok,Bool.and_eq_true] at h
    rcases le_total z ((n:ℝ)/1000) with a|a
    · exact il _ h.1 hx hy ⟨hz.1,a⟩
    exact ir _ h.2 hx hy ⟨a,hz.2⟩

end FullOrbit.Pack
