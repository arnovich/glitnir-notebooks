import SilentMove.Moments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp

/-! # The attaining command

On a circle, remove a gap of phase width 2δ at zero. Reading that same
circle n times gives n equally spaced velocity pulses. -/
noncomputable section
namespace SilentMove
open Real MeasureTheory Set

def gate (δ s : ℝ) : ℝ := if cos s < cos δ then 1 else 0
def comb (n : ℕ) (δ t : ℝ) := gate δ (n*t)

theorem gate_period (δ : ℝ) : Function.Periodic (gate δ) turn := by
  intro t
  simp [gate,turn]

theorem gate_int (δ a b : ℝ) : IntervalIntegrable (gate δ) volume a b := by
  have hm : MeasurableSet {t | cos t < cos δ} := measurableSet_lt continuous_cos.measurable
    measurable_const
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume a b := intervalIntegrable_const
  exact ⟨hi.1.indicator hm,hi.2.indicator hm⟩

theorem gate_open {t δ : ℝ} (ht : t ∈ Icc 0 turn) (hl : 0 ≤ δ) (hr : δ ≤ π) :
    cos t < cos δ ↔ t ∈ Ioo δ (turn-δ) := by
  unfold turn at *
  rcases le_total t π with h|h
  · constructor
    · intro he
      have hlt : δ < t := by
        by_contra! hle
        exact he.not_ge (cos_le_cos_of_nonneg_of_le_pi ht.1 hr hle)
      exact ⟨hlt,by linarith⟩
    · exact fun he => cos_lt_cos_of_nonneg_of_le_pi hl h he.1
  · rw [← cos_two_pi_sub t]
    constructor
    · intro he
      have hlt : δ < 2*π-t := by
        by_contra! hle
        exact he.not_ge (cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) hr hle)
      exact ⟨by linarith,by linarith⟩
    · exact fun he => cos_lt_cos_of_nonneg_of_le_pi hl (by linarith) (by linarith [he.2])

theorem gate_length {δ : ℝ} (hl : 0 ≤ δ) (hr : δ ≤ π) :
    distance (gate δ) = turn - 2*δ := by
  have h : EqOn (gate δ) ((Ioo δ (turn-δ)).indicator (fun _ => (1:ℝ))) window := by
    intro t ht
    rw [window,uIcc_of_le two_pi_pos.le] at ht
    simp only [gate,indicator,gate_open ht hl hr]
  rw [distance,intervalIntegral.integral_congr h,intervalIntegral.integral_of_le two_pi_pos.le,
    setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr (show
      Ioo δ (turn-δ) ⊆ Ioc (0:ℝ) turn from fun t ht => ⟨hl.trans_lt ht.1,by linarith [ht.2]⟩)]
  simp [turn]
  rw [max_eq_left (by linarith)]
  ring

theorem comb_distance {n : ℕ} (hn : 0 < n) {δ : ℝ} (hl : 0 ≤ δ) (hr : δ ≤ π) :
    distance (comb n δ) = turn - 2*δ := by
  have h := (gate_period δ).intervalIntegral_add_zsmul_eq (n : ℤ) 0 (gate_int δ)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at h
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold distance comb
  rw [intervalIntegral.integral_comp_mul_left (gate δ) hn',mul_zero,h,smul_eq_mul,
    inv_mul_cancel_left₀ hn']
  exact gate_length hl hr

theorem comb_admitted {n : ℕ} (hn : 0 < n) {δ : ℝ} (hr : δ ≤ π) :
    Command (turn - 2*δ/n) (comb n δ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · have hm : MeasurableSet {t : ℝ | cos (n*t) < cos δ} :=
      measurableSet_lt (by fun_prop) measurable_const
    have hi : IntegrableSpeed (fun _ => 1) := intervalIntegrable_const
    exact ⟨hi.1.indicator hm,hi.2.indicator hm⟩
  · intro t _
    unfold comb gate
    split <;> simp
  intro t ht hout
  have h : ¬cos (n*t) < cos δ := by
    intro hlt
    apply hout
    change t ∈ Ioo (π-(2*π-2*δ/n)/2) (π+(2*π-2*δ/n)/2)
    have h₁ : δ < n*t := by
      by_contra! ht'
      exact hlt.not_ge (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hn'.le ht.1) hr ht')
    have h₂ : δ < n*(2*π-t) := by
      by_contra! ht'
      have h := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hn'.le (sub_nonneg.mpr ht.2)) hr ht'
      rw [mul_sub,cos_nat_mul_two_pi_sub] at h
      exact hlt.not_ge h
    constructor <;> field_simp <;> linarith
  simp [comb,gate,h]

/-- Shifting one period in either direction and adding cancels the sine terms.
This avoids complex division and applies to either quadrature. -/
private theorem orthogonal {g : ℝ → ℝ} {d r : ℝ}
    (hi : IntegrableSpeed g) (ht : Function.Periodic g turn)
    (hs : ∀ t, g (t+d) + g (t-d) = r * g t) (hr : r ≠ 2) : distance g = 0 := by
  have shift (b : ℝ) : distance (fun t => g (t+b)) = distance g := by
    unfold distance
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm turn]
    simpa only [zero_add] using ht.intervalIntegral_add_eq b 0
  have integrable (b : ℝ) : IntegrableSpeed (fun t => g (t+b)) :=
    (IntervalIntegrable.comp_add_right_iff).mpr (ht.intervalIntegrable₀ two_pi_pos.ne' hi _ _)
  have he : distance g + distance g = r * distance g := by
    calc
      _ = distance (fun t => g (t+d)) + distance (fun t => g (t+ -d)) :=
        congrArg₂ (· + ·) (shift d).symm (shift (-d)).symm
      _ = distance (fun t => r * g t) := by
        unfold distance
        rw [← intervalIntegral.integral_add (integrable d) (integrable (-d))]
        simp_rw [← sub_eq_add_neg,hs]
      _ = _ := intervalIntegral.integral_const_mul _ _
  exact (mul_eq_zero.mp (show (r-2)*distance g = 0 by linarith)).resolve_left (sub_ne_zero.mpr hr)

theorem comb_quiet {n : ℕ} (hn : 0 < n) {δ : ℝ} (hr : δ ≤ π) :
    Quiet n (comb n δ) := by
  have hi := (comb_admitted hn hr).integrable
  rw [quiet_iff hi]
  intro j hj hjn
  let d : ℝ := turn/n
  have hd : (n:ℝ)*d = turn := by unfold d; field_simp
  have next (t : ℝ) : comb n δ (t+d) = comb n δ t := by
    unfold comb
    rw [mul_add,hd,gate_period δ _]
  have prev (t : ℝ) : comb n δ (t-d) = comb n δ t := by
    simpa using (next (t-d)).symm
  have hp (t : ℝ) : comb n δ (t+turn) = comb n δ t := by
    simp only [comb,gate,turn,mul_add,cos_add_nat_mul_two_pi]
  have hne : 2 * cos (j*d) ≠ 2 := by
    have hl : 0 < j*d := by unfold d turn; positivity
    have hu : j*d < 2*π := by
      have : (j:ℝ) < n := by exact_mod_cast hjn
      exact (mul_lt_mul_of_pos_right this (show 0 < d by unfold d turn; positivity)).trans_eq hd
    intro he
    have := (cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < j*d) hu).mp (by linarith)
    exact hl.ne' this
  constructor
  · apply orthogonal (d := d) (r := 2*cos (j*d)) (g := fun t => comb n δ t * cos (j*t))
      (hi.mul_continuousOn (by fun_prop)) _ _ hne
    · intro t
      simp only [hp t, mul_add,turn,cos_add_nat_mul_two_pi]
    · intro t
      rw [next,prev,mul_add,mul_sub,cos_add,cos_sub]
      ring
  · apply orthogonal (d := d) (r := 2*cos (j*d)) (g := fun t => comb n δ t * sin (j*t))
      (hi.mul_continuousOn (by fun_prop)) _ _ hne
    · intro t
      simp only [hp t, mul_add,turn,sin_add_nat_mul_two_pi]
    · intro t
      rw [next,prev,mul_add,mul_sub,sin_add,sin_sub]
      ring

end SilentMove
