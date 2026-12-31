import SAIF.Residual
import SAIF.Vector

/-! # The entire tube over a unit time interval

For a fixed segment the centre is polynomial and the radii are affine.
The two endpoint radii bound every intermediate radius. The explicit inverse
frame then gives bounds in physical coordinates, before any use of the
differential equation. We also enclose the exact secant coefficients.
-/

namespace SAIF.Tube
open Set

def both (a b : Ball) : Ball := ⟨0, 0, Nat.max a.mag.p b.mag.p⟩

private theorem left_rad (a b : Ball) : a.mid ≤ (both a b).rad := by
  refine (le_abs_self a.mid).trans ((has_mid a).mag.trans ?_)
  have step : (a.mag.p : ℝ) ≤ (Nat.max a.mag.p b.mag.p : ℕ) := by
    exact_mod_cast Nat.le_max_left _ _
  simpa only [Ball.mid, Ball.mag, Nat.cast_zero, sub_zero, both, Ball.rad] using
    div_le_div_of_nonneg_right step scale_pos.le

private theorem right_rad (a b : Ball) : b.mid ≤ (both a b).rad := by
  rw [show both a b = both b a by simp [both, Nat.max_comm]]
  exact left_rad b a

theorem has_both {a b : Row Ball} {s z : ℝ} {i : Fin 5}
    (ht : s ∈ Icc (0 : ℝ) 1) (hz : |z| ≤ affine (mids a) (mids b) s i) :
    (both (a i) (b i)).Has z := by
  have hh : (both (a i) (b i)).mid = 0 := by simp [Ball.mid, both]
  rw [Ball.Has, hh, sub_zero]
  apply hz.trans
  change (a i).mid + s * ((b i).mid - (a i).mid) ≤ _
  linarith [mul_le_mul_of_nonneg_left (left_rad (a i) (b i)) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (right_rad (a i) (b i)) ht.1]

def extent (loaded : Bool) (P : Row Jet) (a b : Row Ball) : Row Ball :=
  let e := fun i => both (a i) (b i)
  fun i => (P i).range + mix (back loaded) e i

theorem has_extent {loaded : Bool} {P : Row Jet} {a b : Row Ball}
    {s : ℝ} {v p : State} (ht : s ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, Jet.Fits s (P i) (p i))
    (box : ∀ i, |mix (realFrame loaded) (v - p) i| ≤ affine (mids a) (mids b) s i)
    (i : Fin 5) : (extent loaded P a b i).Has (v i) := by
  have h := has_dot (has_back loaded i) (fun j => has_both ht (box j))
  change Ball.Has (dot (back loaded i) (fun j => both (a j) (b j))) (mix (realBack loaded) (mix (realFrame loaded) (v - p)) i) at h
  rw [unmix, Pi.sub_apply] at h
  have result := ((hp i).range ht).add h
  rwa [show p i + (v i - p i) = v i by ring] at result

def totalZ (v : Row Ball) : Ball := (⟨147261000000000000, 0, 0⟩ : Ball) + v 3

theorem has_totalZ {v : Row Ball} {x : State} (hv : ∀ i, (v i).Has (x i)) :
    (totalZ v).Has (kappa + x 3) := by
  unfold totalZ
  exact Ball.Has.add (by norm_num [Ball.scaled_has, kappa, scale]) (hv 3)

def secRange (L : Ball) (P : Row Jet) (v u : Row Ball) : Row Ball :=
  let c : Ball := ⟨Nat.mul 316129 (Nat.mul 147261 10000000), 0, 0⟩
  let g := c * (denom P).inv * (totalZ v).inv
  coeff ⟨30000000000000000, 0, 0⟩ ⟨8000000000000000000, 0, 0⟩
    ⟨1200000000000000000, 0, 0⟩ g (L.cut - (P 4).range)
    (v 1) (P 3).range (v 2 + v 3 + (P 3).range) u

theorem has_secRange {L : Ball} {P : Row Jet} {v u : Row Ball} {p x m : State}
    (hp : ∀ i, (P i).range.Has (p i)) (hv : ∀ i, (v i).Has (x i))
    (hu : ∀ i, (u i).Has (m i)) (ha : (denom P).pos = true)
    (hb : (totalZ v).pos = true) (j : Fin 5) :
    (secRange L P v u j).Has (sec L.mid x p m j) := by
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
      (L.cut_has.sub (hp 4)))
  · exact (((hu 2).mul d).add ((eight.mul (hu 3)).mul (hp 3))).neg
  · exact (((hg.mul (hu 0)).add (d.mul (hu 3))).add
      ((eight.mul (hu 3)).mul (((hv 2).add (hv 3)).add (hp 3)))).neg
  · exact ((hu 1).sub (loss.mul (hu 4))).sub (((hu 4).sub (hu 1)).mul (hv 1))

end SAIF.Tube
