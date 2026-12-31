import SAIF.Enclosure
import SAIF.Path

/-! # Two endpoint inequalities for every face

The calculations are repeated in the kernel on rational inputs. An entry on
the diagonal contributes its upper endpoint. Other entries contribute a
bound on their absolute value. Time is normalized separately on each arc.
-/

namespace SAIF.Tube

def faceBound (i j : Fin 5) (q : Ball) : Ball :=
  if i = j then ⟨Nat.add q.p q.r, q.n, 0⟩ else q.mag

theorem faceBound_ok {z : ℝ} {q : Ball} (hq : q.Has z) (i j : Fin 5) :
    cap i j z ≤ (faceBound i j q).mid := by
  by_cases e : i = j
  · rw [cap, faceBound, ite_eq_left e, ite_eq_left e]
    have h := (abs_le.mp hq).2
    have hu : (⟨Nat.add q.p q.r, q.n, 0⟩ : Ball).mid = q.mid + q.rad := by
      change (((q.p + q.r : ℕ) : ℝ) - q.n) / scale =
        ((q.p : ℝ) - q.n) / scale + (q.r : ℝ) / scale
      push_cast
      ring
    rw [hu]
    linarith
  · rw [cap, faceBound, ite_eq_right e, ite_eq_right e]
    exact hq.mag

def matrix (f : Bool) (L h : Ball) (P : Row Jet) (v : Row Ball) : Mat Ball :=
  fun i =>
    let u := secRange L P v (frame f i)
    fun j => faceBound i j (h.cut * along u (back f) j)

def budget (f : Bool) (L h : Ball) (P V : Row Jet) : Row Ball :=
  let r := defect L h P V
  fun i => (dot (frame f i) r).mag

def inward (a b w : Row Ball) (K : Mat Ball) : Bool :=
  every fun i =>
    let room := (b i).cut - (a i).cut - w i
    (room - dot (K i) a).pos && (room - dot (K i) b).pos

def test (f : Bool) (L h low high : Ball) (p : Row Quintic.Arc)
    (a b : Row Ball) : Bool :=
  let P := fun i => (p i).curve
  let V := fun i => (p i).slope
  let v := extent f P a b
  (denom P).pos && (totalZ v).pos && (v 1 - low.cut).pos &&
    (high.cut - v 1).pos && inward a b (budget f L h P V) (matrix f L h P v)

theorem inward_ok {a b w : Row Ball} {K : Mat Ball} (ok : inward a b w K = true)
    (i : Fin 5) :
    (w i).mid + dot (mids (K i)) (mids a) < (b i).mid - (a i).mid ∧
    (w i).mid + dot (mids (K i)) (mids b) < (b i).mid - (a i).mid := by
  have room := ((b i).cut_has.sub (a i).cut_has).sub (has_mid (w i))
  have hs (r : Row Ball) :
      (dot (K i) r).Has (dot (mids (K i)) (mids r)) :=
    has_dot (fun j => has_mid _) (fun j => has_mid _)
  have bothEnds := every_eq.mp ok i
  rw [Bool.and_eq_true] at bothEnds
  have l := (room.sub (hs a)).pos bothEnds.1
  have u := (room.sub (hs b)).pos bothEnds.2
  constructor <;> linarith

end SAIF.Tube
