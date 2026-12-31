import Pair.Ceiling

/-! # A strict separation from both one-drive optima

The gap holds for the entire attainable set with the same constant. This
distinguishes a loss in the supremum from failure to attain a supremum. -/
namespace Chain
noncomputable section

variable {g K P S : ℝ}

theorem envelope_swap (g K P S : ℝ) : envelope g K P S = envelope g K S P := by
  unfold envelope
  rw [mul_comm (S+2*g) (P+2*g)]
  split <;> ring

private theorem left_strict (hg : 0 < g) (hK : 0 < K) (hP : 0 < P) (hS : 0 < S)
    (hp : (P-2*g)*(S+2*g) < 4*K^2) :
    envelope g K P S < limit g K S := by
  unfold envelope limit
  split
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have h := sq_pos_of_pos (sub_pos.mpr hp)
    linear_combination 2*K^2*S * h
  · rename_i h
    have hw : P*(S+2*g) < 4*K^2 := by
      exact (mul_lt_mul_of_pos_right (show P < P+2*g by linarith) (by positivity)).trans
        (not_le.mp h)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linear_combination g*S*(S+2*g) * hw

theorem strict_region (hg : 0 < g) (hK : 0 < K) (hS : 0 < S)
    (hp : P^2 < 4*(g^2+K^2)) (hs : S^2 < 4*(g^2+K^2)) :
    (P-2*g)*(S+2*g) < 4*K^2 := by
  rcases le_total P (2*g) with h | h
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))
      (by positivity)
  rcases le_total S P with b | b
  · have hh := mul_le_mul_of_nonneg_left (add_le_add_left b (2*g)) (sub_nonneg.mpr h)
    linarith only [hh,hp]
  · have hh := mul_le_mul_of_nonneg_right (sub_le_sub_left b (2*g)) (show 0 ≤ S+2*g by positivity)
    linarith only [hh,hs]

/-- Every pair with two positive subcritical caps has a strict loss relative to
the sharp curve for either single cap, even with arbitrarily long pulses. -/
theorem strict_improvement (hg : 0 < g) (hK : 0 < K) (hP : 0 < P) (hS : 0 < S)
    (hp : P^2 < 4*(g^2+K^2)) (hs : S^2 < 4*(g^2+K^2)) :
    (∀ z ∈ joint g K P S, z ≤ envelope g K P S) ∧
    envelope g K P S < min (limit g K P) (limit g K S) := by
  have a := strict_region hg hK hS hp hs
  have b := strict_region hg hK hP hs hp
  refine ⟨fun _ => two_caps hg hK hP hS a.le b.le, lt_min ?_ (left_strict hg hK hP hS a)⟩
  rw [envelope_swap]
  exact left_strict hg hK hS hP b

end
end Chain
