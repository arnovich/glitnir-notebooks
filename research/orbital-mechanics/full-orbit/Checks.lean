import FullOrbitNotebook
open Set Real OrbitLoss Wind
example {T : ℝ} (ht : 0 ≤ T) : FullOrbit.Universal T ↔ T ≤ 2*π := FullOrbit.sharp ht
example : FullOrbit.Universal (2*π) := (FullOrbit.sharp (by positivity)).mpr le_rfl
example {δ : ℝ} (hp : 0 < δ) : ¬FullOrbit.Universal (2*π+δ) := by
  rw [FullOrbit.sharp (by positivity)]
  linarith
#print axioms FullOrbit.compress
#print axioms FullOrbit.sharp

open FullOrbit.Pack
example : verify ⟨0,1000,0,1000,0,1000⟩ (1 + E.X * E.Y * E.Z) = true := by decide +kernel
example : verify ⟨0,1000,0,1000,0,1000⟩ (1 - E.X) = false := by decide +kernel
#print axioms FullOrbit.Pack.check_positive
#print axioms FullOrbit.Pack.certify

/-- The example in the Research Note, with h = 1. -/
example {θ r p q φ R P : ℝ → ℝ}
    (n : Newton (2*π+4) θ (LongWind.Near.target 1 (1/20000)) r p)
    (k : LongWind.Pulses (2*π+4) (1/20000) q)
    (e : q (2*π+4) = 2*π*(1/20000))
    (m : Newton (2*π+4) φ q R P) :
    1/200000 < |r (2*π+4)-R (2*π+4)| + |p (2*π+4)-P (2*π+4)| := by
  have w : LongWind.Near.Window 1 (1/20000) :=
    ⟨by norm_num, by linarith [Real.pi_gt_three], by norm_num, by norm_num⟩
  have a := LongWind.Near.separation (h := 1) (F := 1/20000)
    (θ := θ) (q := q) (r := r) (p := p) (φ := φ) (R := R) (P := P) w
  norm_num [LongWind.Near.deadline, LongWind.budget] at a
  exact a n k e m

#print axioms FullOrbit.unique_pair
