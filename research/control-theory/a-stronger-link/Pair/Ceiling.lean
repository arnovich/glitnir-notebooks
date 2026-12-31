import Pair.Observations

/-! # Eliminating the terminal source and both occupations

The two formulas meet on (P+2g)(S+2g)=4K². The first uses the middle
overlap inequality. The second keeps only the total-loss equation.
The latter still applies above the meeting point but loses precision there. -/

namespace Chain
noncomputable section

variable {g K P S x z A B J : ℝ}

/-- Population envelope for two separately capped drives. -/
def envelope (g K P S : ℝ) : ℝ :=
  if 4*K^2 ≤ (P+2*g)*(S+2*g) then
    16*K^2*P*S / ((P+2*g)*(S+2*g)+4*K^2)^2
  else
    P*S / ((P+2*g)*(S+2*g))

/-- The arithmetic step x²+(1−x)² D/(LP) ≥ D/(LP+D),
with no division by a possibly zero coefficient. -/
theorem remove_occupations {L D E U : ℝ} (hP : 0 < P) (hS : 0 < S)
    (hL : 0 < L) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (left : (1-x)^2 ≤ P*A) (right : z ≤ S*B)
    (total : L*x^2 + D*A + E*B + U*z ≤ L) :
    (P*L+D)*(S*U+E)*z ≤ L^2*P*S := by
  apply le_of_mul_le_mul_left _ hP
  linear_combination P*S*(P*L+D) * total + D*S*(P*L+D) * left + E*P*(P*L+D) * right +
    S * sq_nonneg ((P*L+D)*x-D)

theorem Record.simple (m : Record g K P S x z A B J)
    (hg : 0 < g) (hP : 0 < P) (hS : 0 < S) :
    z ≤ P*S / ((P+2*g)*(S+2*g)) := by
  have h := remove_occupations (L := 1) (U := 1) (D := 2*g) (E := 2*g)
    hP hS one_pos (by positivity) (by positivity) m.input m.output (by linarith only [m.total])
  apply (le_div_iff₀' (by positivity)).mpr
  simpa only [one_pow,mul_one,one_mul] using h

private theorem refined {W U : ℝ} (m : Record g K P S x z A B J)
    (hg : 0 < g) (hK : 0 < K) (hS : 0 < S)
    (hW : W = 4*K^2) (hU : U = (P+2*g)*(S+2*g)) (h : W ≤ U) :
    2*(S+2*g)*W*x^2 + W*(W-(P-2*g)*(S+2*g))*A +
    (S+2*g)^2*(W-(S-2*g)*(P+2*g))*B + 2*(S+2*g)*U*z ≤ 2*(S+2*g)*W := by
  have diff := sub_nonneg.mpr h
  subst W U
  linear_combination 2*(S+2*g)*(4*K^2) * m.total +
    2*(S+2*g)*((P+2*g)*(S+2*g)-4*K^2) * m.flow +
    ((P+2*g)*(S+2*g)-4*K^2) * m.overlap

theorem Record.matched (m : Record g K P S x z A B J)
    (hg : 0 < g) (hK : 0 < K) (hP : 0 < P) (hS : 0 < S)
    (hp : (P-2*g)*(S+2*g) ≤ 4*K^2) (hs : (S-2*g)*(P+2*g) ≤ 4*K^2)
    (h : 4*K^2 ≤ (P+2*g)*(S+2*g)) :
    z ≤ 16*K^2*P*S / ((P+2*g)*(S+2*g)+4*K^2)^2 := by
  let W := 4*K^2
  let U := (P+2*g)*(S+2*g)
  let L := 2*(S+2*g)*W
  let D := W*(W-(P-2*g)*(S+2*g))
  let E := (S+2*g)^2*(W-(S-2*g)*(P+2*g))
  have hw : 0 < W := by unfold W; positivity
  have hl : 0 < L := by unfold L; positivity
  have hd : 0 ≤ D := mul_nonneg hw.le (sub_nonneg.mpr hp)
  have he : 0 ≤ E := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs)
  have H := remove_occupations hP hS hl hd he m.input m.output (refined m hg hK hS rfl rfl h)
  have fst : P*L+D = W*(U+W) := by unfold L D U; ring
  have snd : S*(2*(S+2*g)*U)+E = (S+2*g)^2*(U+W) := by unfold E U; ring
  rw [fst, snd] at H
  apply (le_div_iff₀' (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < W*(S+2*g)^2 by positivity)
  change W*(S+2*g)^2*((U+W)^2*z) ≤ W*(S+2*g)^2*(16*K^2*P*S)
  unfold L at H
  unfold W at H ⊢
  linear_combination H

/-- Two pulse budgets bound the output over all finite windows. -/
theorem two_caps (hg : 0 < g) (hK : 0 < K) (hP : 0 < P) (hS : 0 < S)
    (hp : (P-2*g)*(S+2*g) ≤ 4*K^2) (hs : (S-2*g)*(P+2*g) ≤ 4*K^2)
    (hz : z ∈ joint g K P S) : z ≤ envelope g K P S := by
  obtain ⟨_,_,_,_,m⟩ := observations hP hS hz
  unfold envelope
  split
  · exact m.matched hg hK hP hS hp hs (by assumption)
  · exact m.simple hg hP hS

end
end Chain
