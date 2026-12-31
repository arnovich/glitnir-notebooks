import SAIF.Blend
import SAIF.Clock

/-! # Comparison inequalities on a time and capacity rectangle

The secant coefficients use the range of unoccupied sites on the
reference chord. Keeping the two endpoint differences together avoids
treating capacity and occupancy as independent errors.
-/

namespace SAIF.Tube.Strip
open Set

private def secRange (L : Ball) (P : Row Jet) (v u : Row Ball) : Row Ball :=
  let c : Ball := ⟨Nat.mul 316129 (Nat.mul 147261 10000000), 0, 0⟩
  let g := c * (denom P).inv * (totalZ v).inv
  coeff ⟨30000000000000000, 0, 0⟩ ⟨8000000000000000000, 0, 0⟩
    ⟨1200000000000000000, 0, 0⟩ g L
    (v 1) (P 3).range (v 2 + v 3 + (P 3).range) u

private theorem has_secRange {L : Ball} {ℓ : ℝ} {P : Row Jet} {v u : Row Ball} {p x m : State}
    (hl : L.Has (ℓ - p 4))
    (hp : ∀ i, (P i).range.Has (p i)) (hv : ∀ i, (v i).Has (x i))
    (hu : ∀ i, (u i).Has (m i)) (ha : (denom P).pos = true)
    (hb : (totalZ v).pos = true) (j : Fin 5) :
    (secRange L P v u j).Has (sec ℓ x p m j) := by
  have hc : (⟨Nat.mul 316129 (Nat.mul 147261 10000000), 0, 0⟩ : Ball).Has
      (alpha * kappa) := by norm_num [Ball.scaled_has, alpha, kappa, scale]
  have hg := (hc.mul ((has_denom hp).inv ha)).mul ((has_totalZ hv).inv hb)
  have d : (⟨30000000000000000, 0, 0⟩ : Ball).Has (3 / 100) := by
    norm_num [Ball.scaled_has, scale]
  have eight : (⟨8000000000000000000, 0, 0⟩ : Ball).Has 8 := by
    norm_num [Ball.scaled_has, scale]
  have loss : (⟨1200000000000000000, 0, 0⟩ : Ball).Has (6 / 5) := by
    norm_num [Ball.scaled_has, scale]
  fin_cases j
  · exact (hu 1).sub (hu 0)
  · exact (((hu 3).sub (hu 2)).sub (hu 1)).add (((hu 4).sub (hu 1)).mul
      hl)
  · exact (((hu 2).mul d).add ((eight.mul (hu 3)).mul (hp 3))).neg
  · exact (((hg.mul (hu 0)).add (d.mul (hu 3))).add
      ((eight.mul (hu 3)).mul (((hv 2).add (hv 3)).add (hp 3)))).neg
  · exact ((hu 1).sub (loss.mul (hu 4))).sub (((hu 4).sub (hu 1)).mul (hv 1))

def comparison (f : Bool) (L K h : Ball) (P Q : Row Jet) (v : Row Ball) : Mat Ball :=
  fun i =>
    let u := secRange (free L K P Q) (positions P Q) v (frame f i)
    fun j => faceBound i j (h.cut * along u (back f) j)

def budget (f : Bool) (L K h : Ball) (P Q U V : Row Jet) : Row Ball :=
  fun i => allowance L K h P Q U V (frame f i)

theorem rows {f : Bool} {L K h : Ball} {P Q U V : Row Jet} {a b : Row Ball}
    {w s : ℝ} {x p q u v : State} (hw : w ∈ Icc (0:ℝ) 1) (ht : s ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, Jet.Fits s (P i) (p i)) (hq : ∀ i, Jet.Fits s (Q i) (q i))
    (hu : ∀ i, Jet.Fits s (U i) (u i)) (hv : ∀ i, Jet.Fits s (V i) (v i))
    (dp : (denom P).pos = true) (dq : (denom Q).pos = true)
    (dm : (denom (positions P Q)).pos = true)
    (dx : (totalZ (extent f (positions P Q) a b)).pos = true)
    (box : ∀ j, |mix (realFrame f) (x - chord w p q) j| ≤ affine (mids a) (mids b) s j)
    (i : Fin 5) : ∃ A : State,
      |dot (realFrame f i) ((fun j => h.mid * rate (line w L.mid K.mid) x j) - chord w u v) -
        dot A (mix (realFrame f) (x - chord w p q))| ≤ (budget f L K h P Q U V i).mid ∧
      ∀ j, cap i j (A j) ≤ (comparison f L K h P Q (extent f (positions P Q) a b) i j).mid := by
  let m := realFrame f i
  have pm := has_positions hw ht hp hq
  have insideP := fun i => (pm i).range ht
  have insideX := has_extent ht pm box
  let ℓ := line w L.mid K.mid
  refine ⟨fun j => h.mid * along (sec ℓ x (chord w p q) m) (realBack f) j, ?_, ?_⟩
  · rw [decompose ℓ h.mid x (chord w p q) (chord w u v) m _ _ ((has_totalZ insideX).pos dx)
      ((has_denom insideP).pos dm) (unmix f _)]
    exact allowance_ok hw ht hp hq hu hv (has_frame f i) dp dq dm
  · intro j
    have row := has_secRange (has_free (L := L) (K := K) hw ht hp hq)
      insideP insideX (has_frame f i) dm dx
    exact faceBound_ok (h.cut_has.mul (has_along row (has_back f) j)) i j

abbrev Arc := Row Quintic.Arc

def curves (p : Arc) : Row Jet := fun i => (p i).curve
def slopes (p : Arc) : Row Jet := fun i => (p i).slope
noncomputable def loc (p : Arc) (t : ℝ) : State := fun i => (p i).value t
noncomputable def vel (p : Arc) (t : ℝ) : State := fun i => (p i).rate t

def test (f : Bool) (L K h : Ball) (p q : Arc) (a b : Row Ball) : Bool :=
  let P := curves p
  let Q := curves q
  let v := extent f (positions P Q) a b
  (denom P).pos && (denom Q).pos && (denom (positions P Q)).pos && (totalZ v).pos &&
    inward a b (budget f L K h P Q (slopes p) (slopes q)) (comparison f L K h P Q v)

private theorem combined {Y : ℝ → State} {L h T : ℝ}
    (hd : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s => Y s i)
      (h * rate L (Y t) i) (Icc 0 T) t)
    (u : State) (p q : Arc) (w t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => dot u (Y s - chord w (loc p s) (loc q s)))
      (dot u ((fun i => h * rate L (Y t) i) - chord w (vel p t) (vel q t))) (Icc 0 T) t := by
  have term (i : Fin 5) : HasDerivWithinAt (fun s => u i *
      (Y s i - line w ((p i).value s) ((q i).value s)))
      (u i * (h * rate L (Y t) i - line w ((p i).rate t) ((q i).rate t))) (Icc 0 T) t :=
    ((hd t ht i).sub ((((p i).deriv t).const_mul (1-w)).add
      (((q i).deriv t).const_mul w)).hasDerivWithinAt).const_mul (u i)
  exact ((((term 0).add (term 1)).add (term 2)).add (term 3)).add (term 4)

theorem sound {f : Bool} {L K h : Ball} {p q : Arc}
    {a b : Row Ball} {w T : ℝ} {Y : ℝ → State}
    (ok : test f L K h p q a b = true) (hw : w ∈ Icc (0:ℝ) 1) (hT : T ≤ 1)
    (hd : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s => Y s i)
      (h.mid * rate (line w L.mid K.mid) (Y t) i) (Icc 0 T) t)
    (start : ∀ i, |mix (realFrame f) (Y 0 - chord w (loc p 0) (loc q 0)) i| ≤ (a i).mid) :
    ∀ t ∈ Icc 0 T, ∀ i, |mix (realFrame f) (Y t - chord w (loc p t) (loc q t)) i| ≤
      affine (mids a) (mids b) t i := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨dp, dq⟩, dm⟩, dx⟩, eq⟩ := ok
  let e (s : ℝ) := mix (realFrame f) (Y s - chord w (loc p s) (loc q s))
  let d (s : ℝ) := mix (realFrame f)
    ((fun i => h.mid * rate (line w L.mid K.mid) (Y s) i) - chord w (vel p s) (vel q s))
  have dh : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s => e s i) (d t i) (Icc 0 T) t :=
    fun t ht i => combined hd (realFrame f i) p q w t ht
  have time (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT⟩
  exact affine_tube (a := mids a) (b := mids b) hT dh start
    (fun t ht box => rows (L := L) (K := K) (h := h) (x := Y t) hw (time t ht)
      (fun i => (p i).value_fits t) (fun i => (q i).value_fits t)
      (fun i => (p i).rate_fits t) (fun i => (q i).rate_fits t) dp dq dm dx box)
    (fun i => (inward_ok eq i).1) (fun i => (inward_ok eq i).2)

end SAIF.Tube.Strip
