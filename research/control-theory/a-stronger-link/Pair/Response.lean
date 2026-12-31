import Pair.Form
import Pair.Single

/-! # A test that must decay before the single-drive limit can be reached

The two discrepancies in the integrated bound are denoted e and w.
Adding a small multiple of the source and output errors to (e−αa)²
ensures a positive coefficient on a² in the derivative. -/
namespace Chain.Assist.Tuning
open Set
noncomputable section

variable {g K S l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes} (b : Tuning g K S)

def gain : ℝ := 2*b.β+b.α

def skew : ℝ := (1-b.α)*b.j-g-S

def speed : ℝ := 1/b.β

def penalty : ℝ := response b.α b.β b.skew

theorem speed_pos : 0 < b.speed := one_div_pos.mpr b.beta

theorem penalty_pos : 0 < b.penalty := response_pos b.pos b.beta _

def test (z : Amplitudes) (Y t : ℝ) : ℝ :=
  b.α*((z.x t)^2+(b.m*(z.y t-Y))^2)+(b.first z t-b.α*z.a t)^2

def rate (p s : ℝ → ℝ) (z : Amplitudes) (Y t : ℝ) : ℝ :=
  let u := p t*z.x t
  let v := s t*(b.m*(z.y t-Y))
  let a := z.a t
  let e := b.first z t
  let w := b.last s z Y t
  2*(-b.α*u*a + b.α*(a-e)*v + (e-b.α*a)*((1-b.α)*u-b.gain*a+b.skew*e+v+w))

private theorem variation (hz : Motion g K p s l r z) (Y t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (fun x => b.first z x-b.α*z.a x)
      ((1-b.α)*(p t*z.x t)-b.gain*z.a t + b.skew*b.first z t +
        s t*(b.m*(z.y t-Y))+b.last s z Y t) (Icc l r) t := by
  have h := hz.first t ht
  refine ((h.sub ((hz.second t ht).const_mul b.m)).sub (h.const_mul b.α)).congr_deriv ?_
  unfold gain skew first last
  linear_combination -z.a t * b.tune - z.a t * b.match_eq + (1-b.α)*z.b t * b.aux

theorem test_rate (hz : Motion g K p s l r z) (Y t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (b.test z Y) (b.rate p s z Y t) (Icc l r) t := by
  have hs := ((hz.output t ht).sub_const Y).const_mul b.m
  refine ((((hz.input t ht).pow 2).add (hs.pow 2)).const_mul b.α).add
    ((b.variation hz Y t ht).pow 2) |>.congr_deriv ?_
  unfold rate first
  ring

private theorem scale (p s : ℝ) (z : Amplitudes) (Y t : ℝ) :
    b.α*((p*z.x t)^2+(s*(b.m*(z.y t-Y)))^2) ≤ (p^2+s^2)*b.test z Y t := by
  have ha := b.pos
  unfold test
  linear_combination (p^2+s^2) * sq_nonneg (b.first z t-b.α*z.a t) +
    b.α * sq_nonneg (p*b.m*(z.y t-Y)) + b.α * sq_nonneg (s*z.x t)

theorem lower_rate (p s : ℝ → ℝ) (z : Amplitudes) (Y t : ℝ) :
    -b.speed*(((p t)^2+(s t)^2)*b.test z Y t) -
      b.penalty*((b.first z t)^2+(b.last s z Y t)^2) ≤ b.rate p s z Y t := by
  have he := estimate b.pos b.beta b.small b.skew (z.a t) (p t*z.x t)
    (s t*(b.m*(z.y t-Y))) (b.first z t) (b.last s z Y t)
  apply le_trans _ he
  apply sub_le_sub _ le_rfl
  rw [neg_mul,neg_mul,neg_le_neg_iff,div_eq_mul_inv]
  unfold speed
  rw [one_div,mul_comm b.α, mul_assoc]
  exact mul_le_mul_of_nonneg_left (b.scale _ _ _ _ _) (inv_nonneg.mpr b.beta.le)

theorem initial (iz : Prepared z l) (Y : ℝ) : b.α ≤ b.test z Y l := by
  obtain ⟨ix,ia,ib,iy⟩ := iz
  unfold test first
  rw [ix,ia,ib,iy]
  have ha := b.pos
  linear_combination b.α * sq_nonneg (b.m*Y)

def end_cost : ℝ := b.α + 2*(1-b.α)^2 + 2*b.m^2

theorem end_cost_pos : 0 < b.end_cost := by
  have ha := b.pos
  unfold end_cost
  positivity

theorem final (z : Amplitudes) (r : ℝ) :
    b.test z (z.y r) r ≤ b.end_cost*b.remainder z r := by
  have ha := b.pos
  have hb := b.end_cost_pos
  unfold test first remainder
  have H := mul_le_mul_of_nonneg_left b.high (mul_nonneg hb.le (sq_nonneg (z.b r)))
  unfold end_cost at H ⊢
  linear_combination H + sq_nonneg ((1-b.α)*z.a r + b.m*z.b r) +
    b.α * sq_nonneg (z.a r) + b.α * sq_nonneg (z.b r) +
    2 * sq_nonneg ((1-b.α)*z.x r) + 2 * sq_nonneg (b.m*z.x r) +
    2 * sq_nonneg (b.m*z.a r) + 2 * sq_nonneg ((1-b.α)*z.b r)

end
end Chain.Assist.Tuning
