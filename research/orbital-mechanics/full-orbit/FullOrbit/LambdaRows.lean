import FullOrbit.LambdaLate

/-! Common transfer of the first seven rows and the deficit-scaled row. -/

noncomputable section
namespace FullOrbit.Table
open Set Real FilterGoals
open Lambda hiding upper lower

variable {L d l u a b z : ℝ} {X Y : Arc L}

/-- The two inequalities tested at a single lag. -/
def Valid (X Y : Arc L) (d u N₁ N₂ l : ℝ) : Prop :=
  2*wave u l*ker (d-l) < wave u d*rho X Y (d-l)*N₁ ∧
  2*wave u l*lag (d-l) < margin u (basic d) d*rho X Y (d-l)*N₂

private lemma transfer (E : Taylor) (hd : d < 2*π) (hl : l ∈ Ioc 0 d)
    (hu : 0 < u) (hf : 0 < wave u l)
    {r den c B₁ B₂ N₁ N₂ : ℝ} (hc : 0 < c) (hy : 0 < den)
    (hr : 0 ≤ r) (hr' : r ≤ den*rho X Y (d-l))
    (h₁ : 0 ≤ B₁) (h₁' : B₁ ≤ c*N₁) (h₂ : 0 ≤ B₂) (h₂' : B₂ ≤ c*N₂)
    (p : 0 < lowerP u d * B₁ * r - 2*upper u l*(kernel (d-l)+err)*c*den)
    (q : 0 < lowerQ u d * B₂ * r - 4*u*upper u l*(impulse (d-l)+err)*c*den) :
    Valid X Y d u N₁ N₂ l := by
  have hd' : d ∈ Icc (0:ℝ) (6284/1000) := ⟨hl.1.le.trans hl.2,allowed hd⟩
  have hl' : l ∈ Icc (0:ℝ) (6284/1000) := ⟨hl.1.le,hl.2.trans hd'.2⟩
  have hx : d-l ∈ Icc (0:ℝ) (6284/1000) := ⟨sub_nonneg.mpr hl.2,by linarith [hl.1,hd'.2]⟩
  have h₀ : lowerP u d ≤ 1*wave u d := by rw [one_mul]; exact lower_wave E hd' hu
  exact ⟨bridge hf (ker_nn _) zero_lt_one hc hy (upper_wave E hl' hu) (ker_ub E hx) h₀
    h₁ h₁' hr hr' (by linarith only [p]),
    bridge hf (lag_nn hx.1) (show 0 < 2*u by positivity) hc hy (upper_wave E hl' hu)
      (lag_ub E hx) (margin_lb E hd hd'.1 hu) h₂ h₂' hr hr' (by linarith only [q])⟩

lemma early (E : Taylor) (hd : d < 2*π) (hl : l ∈ Ioc 0 d)
    (hu : 0 < u) (hf : 0 < wave u l) {r den : ℝ}
    (hy : 0 < den) (hr : 0 ≤ r) (hr' : r ≤ den*rho X Y (d-l))
    (test : Early d l u r den) : Valid X Y d u 1 1 l := by
  refine transfer E hd hl hu hf zero_lt_one hy hr hr' zero_le_one
    (by norm_num) zero_le_one (by norm_num) ?_ ?_
  · simpa only [mul_one] using test.1
  simpa only [mul_one] using test.2

private lemma lag_lb_num (E : Taylor) (hl : 700/1000 ≤ l) : 1/100 ≤ lag l := by
  have h₀ : 1/100 ≤ impulse (700/1000) - err := by
    norm_num [impulse,sine,err]
  exact (h₀.trans (lag_lb E (by constructor <;> norm_num))).trans (lag_mono hl)

lemma budget_bounds (E : Taylor) (hl : l ∈ Icc (700/1000:ℝ) (6284/1000))
    (hz : (l ≤ 1 ∧ z = 0) ∨ (1 ≤ l ∧ z = tail l)) :
    0 ≤ budget l z ∧ budget l z ≤ raw l := by
  have hh : l ∈ Icc (0:ℝ) (6284/1000) := ⟨by linarith [hl.1],hl.2⟩
  have low := lag_lb_num E hl.1
  have hh' := lag_error E hh
  have hi := lag_lb E hh
  rcases hz with ⟨hs,rfl⟩|⟨hs,rfl⟩
  · rw [budget,raw,max_eq_right (sub_nonpos.mpr hs),show lag 0 = 0 by simp [lag]]
    unfold err at *
    constructor <;> linarith only [low,hh',hi]
  have hx : l-1 ∈ Icc (0:ℝ) (6284/1000) := ⟨sub_nonneg.mpr hs,by linarith [hl.2]⟩
  have hu := lag_ub E hx
  have hv := lag_lb E hx
  rw [budget,raw,max_eq_left hx.1,tail]
  unfold err at *
  constructor <;> linarith only [low,hh',hi,hu,hv,lag_mono (sub_le_self l zero_le_one)]

lemma blended_bounds (E : Taylor) (hd : d < 2*π) (hl : l ∈ Icc (700/1000:ℝ) (6284/1000))
    (hz : (l ≤ 1 ∧ z = 0) ∨ (1 ≤ l ∧ z = tail l)) (ha : a ∈ Icc (0:ℝ) 1) :
    0 ≤ blended d l z a ∧ blended d l z a ≤ cost d * blend d a l := by
  obtain ⟨hp,hq⟩ := budget_bounds E hl hz
  have hc := cost_pos hd
  rw [blended,blend,mul_add]
  constructor
  · linarith only [mul_nonneg ha.1 hp,mul_nonneg (sub_nonneg.mpr ha.2) hc.le]
  have he : cost d * (a * (raw l / cost d)) = a * raw l := by field_simp
  linarith only [mul_le_mul_of_nonneg_left hq ha.1,he]

lemma middle (E : Taylor) (hd : d < 2*π) (hl : l ∈ Ioc 0 d)
    (hu : 0 < u) (hf : 0 < wave u l) (hlo : 700/1000 ≤ l)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hz : (l ≤ 1 ∧ z = 0) ∨ (1 ≤ l ∧ z = tail l))
    (hr : 0 ≤ floorNum l) (hr' : floorNum l ≤ l*rho X Y (d-l))
    (test : Middle d l u a b z) :
    Valid X Y d u (blend d a l) (blend d b l) l := by
  have hl' : l ∈ Icc (700/1000:ℝ) (6284/1000) := ⟨hlo,hl.2.trans (allowed hd)⟩
  obtain ⟨A,B⟩ := blended_bounds E hd hl' hz ha
  obtain ⟨C,D⟩ := blended_bounds E hd hl' hz hb
  exact transfer E hd hl hu hf (cost_pos hd) hl.1 hr hr' A B C D test.1 test.2

lemma late (E : Taylor) (hd : 5250/1000 ≤ d) (ht : d < 2*π)
    (hl : l ∈ Ioc 0 d) (hf : 0 < wave (gap d/2) l)
    (hr : 0 ≤ lastNum d l) (hr' : lastNum d l ≤ l*rho X Y (d-l))
    (test : Late d l) : Valid X Y d (gap d/2) (finalWeight d l) (finalWeight d l) l := by
  have hl' : l ∈ Icc (0:ℝ) (6284/1000) := ⟨hl.1.le,hl.2.trans (allowed ht)⟩
  have hx : d-l ∈ Icc (0:ℝ) (6284/1000) :=
    ⟨sub_nonneg.mpr hl.2,by linarith [hl.1,allowed ht]⟩
  have hu := half_pos (gap_pos ht)
  have hc := deficit_pos ht
  have hB : 0 ≤ impulse l - err := by
    have low := lag_lb_num E (show 700/1000 ≤ l by
      linarith [active_late hd ht hl.1 hl.2 hf])
    have hh := lag_error E hl'
    unfold err at *
    linarith only [low,hh]
  have hb : impulse l - err ≤ deficit d/2 * finalWeight d l := by
    apply (lag_lb E hl').trans_eq
    unfold finalWeight
    field_simp
  have hp : deficit d ≤ 1 * wave (gap d/2) d := by rw [one_mul]; exact late_wave hd ht
  have hq : deficit d * lastCoef d ≤ 1 * margin (gap d/2) (basic d) d := by
    rw [one_mul]; exact late_margin hd ht
  exact ⟨bridge hf (ker_nn _) zero_lt_one (half_pos hc) hl.1 (upper_wave E hl' hu)
    (ker_ub E hx) hp hB hb hr hr' (by linarith only [mul_pos hc test.1]),
    bridge hf (lag_nn hx.1) zero_lt_one (half_pos hc) hl.1 (upper_wave E hl' hu)
      (lag_ub E hx) hq hB hb hr hr' (by linarith only [mul_pos hc test.2])⟩

end FullOrbit.Table
