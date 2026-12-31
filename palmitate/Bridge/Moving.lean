module

public import Turnover.Transient
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A moving comparison for cumulative synthesis with a large initial stock

Compare PL to an upper reference S + D exp(−ℓt). Its excess above S
reduces the guaranteed input by a decreasing amount. Charging this
penalty throughout the interval at its initial value would underestimate
production when the initial PL bound is large.

The comparison uses four expressions, one for each step. The first
pays for the possible loss of the stock and the others account for
substrates in transit. Each expression needs to increase only while
negative and no larger than its predecessor in the cycle.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set

/-- Scalar sufficient conditions. The threshold K accounts for PA and
the intermediates retained by the comparison. The discriminant condition
places the input line strictly under a saturating rate at all excesses. -/
structure Support (S r K m ℓ D T δ θ : ℝ) : Prop where
  scale : 0 ≤ S
  reserve : 0 ≤ K
  slope : 0 < m
  decay : 0 < ℓ
  excess : 0 ≤ D
  maxRate : r ≤ 1.449
  charge : 0 ≤ θ
  cap : θ ≤ u
  offer : r - m * D * δ < 5000 * θ * eB
  stock : r < growth * (S - K)
  speed : ℓ ≤ growth + m
  disc : (r + 100 * θ * eB - m * (ki + S)) ^ 2 <
    4 * m * ((1-θ) * kB * ki * eB - (r + 100 * θ * eB) * (ki + S))
  discount : δ ≤ Real.exp (-ℓ * T)
  service : (r - m * D * δ) * (10 + (K - 0.217)) < vmax * (K - 0.217)

namespace Support
variable {S r K m ℓ D T δ θ : ℝ} (p : Support S r K m ℓ D T δ θ)

def loaded (θ : ℝ) (x : State) := x.P + x.L + θ * x.b

include p

theorem transit {x : State} (hx : x.Physical) :
    0 ≤ loaded θ x ∧ loaded θ x ≤ x.first := by
  unfold loaded State.first
  constructor
  · exact add_nonneg (add_nonneg (State.P_nonneg _ hx) (State.L_nonneg _ hx))
      (mul_nonneg p.charge hx.b)
  · exact add_le_add_right (mul_le_mul_of_nonneg_right p.cap hx.b) _

theorem input {x : State} (hx : x.Physical) (hd : x.donor = 5)
    {e : ℝ} (he : 0 ≤ e) (hw : x.W ≤ S + e) (hδ : D * δ ≤ e) :
    r - m * e < x.B + θ * (x.netB - x.B) := by
  let f := kB * ki / (ki + (S + e))
  have ha : 5000 ≤ x.assocB := by
    unfold State.assocB
    rw [hd]
    linarith only [hx.otherB]
  have hb : f * x.b ≤ x.B := by
    apply mul_le_mul_of_nonneg_right _ hx.b
    exact div_le_div_of_nonneg_left (by norm_num [kB, ki])
      (add_pos_of_pos_of_nonneg (by norm_num [ki]) hx.W) (add_le_add_right hw _)
  have hc : r - m * e < 5000 * θ * eB := by
    linarith only [p.offer, mul_le_mul_of_nonneg_left hδ p.slope.le]
  have hi : r - m * e < ((1-θ) * f - 100*θ) * eB := by
    have hn : 0 < ki + (S + e) := add_pos_of_pos_of_nonneg
      (by norm_num [ki]) (add_nonneg p.scale he)
    have hf : f * (ki + (S + e)) = kB * ki := div_mul_cancel₀ _ hn.ne'
    apply lt_of_mul_lt_mul_right _ hn.le
    apply lt_of_mul_lt_mul_left _ p.slope.le
    have hs := sq_nonneg (2*m*e - (r + 100*θ*eB - m*(ki+S)))
    linarith only [hs, p.disc, congrArg (fun y => m * (1-θ) * y * eB) hf]
  have hl := affine_floor hc hi hx.b hx.b_le
  have hm := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx.b_le)
  unfold State.netB
  have hc' : 0 ≤ 1 - θ := sub_nonneg.mpr (p.cap.trans (by norm_num [u]))
  linarith only [hl, mul_le_mul_of_nonneg_left hm p.charge, mul_le_mul_of_nonneg_left hb hc']

omit p in
theorem dE (a t : ℝ) :
    HasDerivAt (fun s => D * Real.exp (-ℓ * (s-a))) (-ℓ * (D * Real.exp (-ℓ * (t-a)))) t := by
  apply (((((hasDerivAt_id' t).sub_const a).const_mul (-ℓ)).exp).const_mul D).congr_deriv
  ring

/-- Cumulative lower bound over a single clamped interval. -/
theorem guarantee {z : ℝ → State} {a b : ℝ} (hz : Balance z (Icc a b))
    (hd : Clamped z (Icc a b)) (hw : (z a).W ≤ S + D) (hab : a ≤ b) (hT : b-a = T) :
    r * T - (m / ℓ) * (D - D * δ) - K ≤ (z b).G - (z a).G := by
  let E := fun s => D * Real.exp (-ℓ * (s-a))
  let C := fun s => r * (s-a) - (m / ℓ) * (D - E s)
  let q := fun s => r - m * E s
  let A := fun s => (z s).G - (z a).G - C s
  have de (s) : HasDerivAt E (-ℓ * E s) s := dE a s
  have dc (s) : HasDerivAt C (q s) s := by
    apply ((((hasDerivAt_id' s).sub_const a).const_mul r).fun_sub
      (((de s).const_sub D).const_mul (m/ℓ))).congr_deriv
    have h := p.decay.ne'
    unfold q
    field_simp
  have dA (s) (hs : s ∈ Icc a b) :
      HasDerivWithinAt A ((z s).J - q s) (Icc a b) s :=
    ((hz.dG s hs).sub_const _).fun_sub (dc s).hasDerivWithinAt
  have df (s) (hs : s ∈ Icc a b) :=
    (((dA s hs).add_const S).fun_add (de s).hasDerivWithinAt).fun_sub (hz.dW s hs)
  have dg (s) (hs : s ∈ Icc a b) :=
    (dA s hs).add (((hz.dP s hs).add (hz.dL s hs)).add ((hz.db s hs).const_mul θ))
  have dh (s) (hs : s ∈ Icc a b) :=
    (dA s hs).add (((hz.dP s hs).add_const 0.21).add ((hz.dc s hs).const_mul v))
  have dj (s) (hs : s ∈ Icc a b) := (dA s hs).add_const K
  suffices hh : 0 ≤ A b + K by
    have hf := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p.discount p.excess)
      (div_nonneg p.slope.le p.decay.le)
    unfold A C E at hh
    rw [hT] at hh
    linarith only [hh, hf]
  refine (four_bounds (f := fun s => A s + S + E s - (z s).W)
    (g := fun s => A s + loaded θ (z s)) (h := fun s => A s + (z s).second)
    (j := fun s => A s + K) (k := 0)
    (fun s hs => (df s hs).continuousWithinAt)
    (fun s hs => (dg s hs).continuousWithinAt)
    (fun s hs => (dh s hs).continuousWithinAt)
    (fun s hs => (dj s hs).continuousWithinAt) ?_ ?_ b (right_mem_Icc.mpr hab)).2.2.2
  · have hx := hz.physical a (left_mem_Icc.mpr hab)
    have hg := (p.transit hx).1
    have hh := (State.P_nonneg _ hx).trans (State.second_ge hx)
    have ha : A a = 0 := by simp [A, C, E]
    have he : E a = D := by simp [E]
    simpa only [ha, he, zero_add, sub_nonneg] using And.intro hw ⟨hg, hh, p.reserve⟩
  intro s hs
  have hx := hz.physical s hs
  have he : 0 ≤ E s := mul_nonneg p.excess (Real.exp_pos _).le
  have hδ : D * δ ≤ E s := by
    apply mul_le_mul_of_nonneg_left _ p.excess
    apply p.discount.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith only [hs.2,hT]) (neg_nonpos.mpr p.decay.le)
  have hr : q s ≤ 1.449 := by unfold q; linarith only [p.maxRate, mul_nonneg p.slope.le he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ h
    refine ⟨_, df s hs, ?_⟩
    unfold q State.removal
    have ha := mul_le_mul_of_nonneg_left h (by norm_num [growth] : 0 ≤ growth)
    linarith only [ha, p.stock, mul_le_mul_of_nonneg_right p.speed he]
  · intro _ h
    have hp := (p.transit hx).1
    have hm := p.input hx (hd s hs) he (by linarith only [hp, h]) hδ
    refine ⟨_, dg s hs, ?_⟩
    unfold q
    linarith only [hm]
  · intro _ h
    have hm := State.second_rate hx (hd s hs)
      (enough_L hx (by linarith only [h, (p.transit hx).2]))
    exact ⟨_, dh s hs, by linarith only [hm, hr]⟩
  · intro _ h
    have hi : q s ≤ r - m * D * δ := by
      unfold q
      linarith only [mul_le_mul_of_nonneg_left hδ p.slope.le]
    have hc := hx.c_le
    unfold eC at hc
    unfold State.second v at h
    have hp : K - 0.217 ≤ (z s).P := by linarith only [hc,h]
    have hm : q s < (z s).J := by
      refine State.plenty_PA hx hp (hr.trans_lt (by norm_num [vmax])) ?_
      exact (mul_le_mul_of_nonneg_right hi (by linarith only [p.reserve])).trans_lt p.service
    exact ⟨_, dj s hs, by linarith only [hm]⟩

end Support

/-- Seven Taylor terms and a two-sided remainder suffice for both
discount factors. All comparisons are rational. -/
theorem discount_lower {x δ : ℝ} (hx : |x| ≤ 1)
    (h : δ ≤ (∑ j ∈ Finset.range 7, x ^ j / (j.factorial : ℝ)) -
      |x|^7 * (8 / ((Nat.factorial 7 : ℝ) * 7))) : δ ≤ Real.exp x := by
  have he := (abs_le.mp (Real.exp_bound hx (n := 7) (by norm_num))).1
  norm_num only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at he
  linarith only [he, h]

/-- Ten minutes including the first ten seconds. -/
theorem ten_minutes_2732 {z : ℝ → State} (hz : Balance z (Icc 0 600))
    (hd : Clamped z (Icc 0 600)) (hw : (z 0).W ≤ 2732) :
    796.69 ≤ (z 600).G - (z 0).G := by
  have p : Support 2434.89 1.447223 22.85 0.00036 0.0009599 297.11 600 0.56217 0.000617 := by
    constructor <;> norm_num [growth, ki, kB, eB, u, vmax]
    apply discount_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  apply le_trans _ (p.guarantee hz hd (by linarith only [hw]) (by norm_num) (by norm_num))
  norm_num

/-- Only the 590 s after the initial ten seconds. -/
theorem last_minutes_2732 {z : ℝ → State} (hz : Balance z (Icc 10 600))
    (hd : Clamped z (Icc 10 600)) (hw : (z 10).W ≤ 2732) :
    782.85 ≤ (z 600).G - (z 10).G := by
  have p : Support 2434.87 1.447229 22.82 0.00036 0.0009599 297.13 590 0.56759 0.000617 := by
    constructor <;> norm_num [growth, ki, kB, eB, u, vmax]
    apply discount_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  apply le_trans _ (p.guarantee hz hd (by linarith only [hw]) (by norm_num) (by norm_num))
  norm_num

end Bridge
