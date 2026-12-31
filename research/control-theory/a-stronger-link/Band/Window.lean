import Band.Strict
import Band.Support

/-! # A necessary finite band for reaching the ceiling

Write R=4K²/[(P+2g)(S+2g)]. For unequal budgets, reaching the
ceiling requires 1<R<1+(P+S)²/[3(S−P)²]. Both endpoints are
excluded. Sufficiency throughout this band is not asserted. -/
namespace Chain
open Set
noncomputable section

variable {g K P S : ℝ}

namespace Band

private theorem algebra {c d h R : ℝ} (hh : 0 < h) (hd : 0 < d)
    (over : 1 < R) (mass : d^2*R = h^2-c^2)
    (support : ∀ a b e, a*c+b*d+e*(-c*(R-1)*d/2) ≤ ∫ t in (-h/2)..(h/2), weight a b e t) :
    3*c^2*(R-1) < h^2 := by
  have hc : c^2+d^2 < h^2 := by
    linarith only [mass,mul_pos (sq_pos_of_pos hd) (sub_pos.mpr over)]
  have strict := bessel hh hc support
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (sq_pos_of_pos hh)] at strict
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (sq_nonneg d) (sub_nonneg.mpr over.le))
  linear_combination strict - h^2*mass

theorem Scale.inside (q : Scale g K P S)
    (sharp : IsLUB (joint g K P S) (envelope g K P S))
    (over : (P+2*g)*(S+2*g) < 4*K^2) :
    3*(S-P)^2*(4*K^2/((P+2*g)*(S+2*g))-1) < (P+S)^2 := by
  have hg := q.hg
  have hp := q.hp
  have hs := q.hs
  have ht : 1 < ratio g K P S := (one_lt_div (by positivity)).mpr over
  rw [← neg_sq (S-P),neg_sub]
  refine algebra (R := ratio g K P S) (add_pos hp hs) q.mass_pos ht ?_ ?_
  · rw [q.mass_square]
    ring
  · intro a b e
    simpa only [tilt,neg_sub] using q.support_bound sharp a b e

end Band

theorem optimal_below (hg : 0 < g) (hp : 0 < P) (hs : 0 < S) (hne : P ≠ S)
    (h : K ∈ optimal_couplings g P S) :
    4*K^2/((P+2*g)*(S+2*g)) < 1+(P+S)^2/(3*(S-P)^2) := by
  have over := optimal_above hg hp hs hne h
  obtain ⟨q⟩ := Band.scale hg hp hs over h.1
  have hs' : IsLUB (joint g K P S) (envelope g K P S) := by
    rw [envelope,ite_eq_right (not_le.mpr over)]
    exact h.2
  have H := q.inside hs' over
  have hd : 0 < 3*(S-P)^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
  exact sub_lt_iff_lt_add'.mp ((lt_div_iff₀' hd).mpr H)

/-- Outside the necessary open band the gap is uniform over all
pulse windows. There is no small-budget hypothesis. -/
theorem off_band (hg : 0 < g) (hk : 0 ≤ K) (hp : 0 < P) (hs : 0 < S) (hne : P ≠ S)
    (h : 4*K^2/((P+2*g)*(S+2*g)) ∉ Ioo 1 (1+(P+S)^2/(3*(S-P)^2))) :
    sSup (joint g K P S) < P*S/((P+2*g)*(S+2*g)) := by
  apply lt_of_le_of_ne (csSup_le (joint_nonempty K g hp.le hs.le) (simple_ceiling hg hp hs K))
  intro e
  have v := (optimal_iff hg hp hs K).mpr ⟨hk,e⟩
  exact h ⟨(one_lt_div (by positivity)).mpr (optimal_above hg hp hs hne v),
    optimal_below hg hp hs hne v⟩

end
end Chain
