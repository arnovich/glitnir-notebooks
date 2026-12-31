import SaltPulse.Sharp

/-!
# The ambiguity interval has positive width

The boundary locations are not independent. For a clock of speed v,
the location conjugate to c is v²(1−c)/(v²+c). A faster clock assigns a
strictly larger conjugate in the interior. This proves a gap for every
nondegenerate low-level duration, without numerical inequalities.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory

def partner (v c : ℝ) : ℝ := v^2*(1-c)/(v^2+c)

variable {v c e b k W R : ℝ}

theorem conjugate (hv : 0 < v) (hc : c ∈ Icc (0:ℝ) 1) :
    travel v c + travel v (partner v c) = travel v 1 := by
  obtain ⟨hl,hh⟩ := hc
  have P : 0 < v^2+c := by positivity
  have L : c/v * (partner v c/v) < 1 := by
    rw [partner]
    field_simp
    nlinarith
  rw [travel,travel,travel,← add_div,Real.arctan_add L]
  have H := sub_pos.mpr L
  have N : (c/v + partner v c/v)/(1-c/v*(partner v c/v)) = 1/v := by
    apply (div_eq_div_iff H.ne' hv.ne').mpr
    unfold partner
    field_simp
    ring
  rw [N]

theorem partner_strict (hb : 0 < b) (hk : b < k) (hc : c ∈ Ioo (0:ℝ) 1) :
    partner b c < partner k c := by
  have K := hb.trans hk
  obtain ⟨hl,hh⟩ := hc
  unfold partner
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have J : 0 < k^2-b^2 := by nlinarith
  nlinarith only [mul_pos (mul_pos J hl) (sub_pos.mpr hh)]

theorem positive_gap (hb : 0 < b) (hk : b < k) (hw : 0 < W) (hmax : W < 2*travel b 1)
    (hc : c ∈ Icc (0:ℝ) 1) (C : W = 2*(travel b 1 - travel b c))
    (E : W = 2*travel b e) :
    2*travel k c < 2*(travel k 1 - travel k e) := by
  have K := hb.trans hk
  have eq : e = partner b c := (travel_strict hb).injective (by linarith [conjugate hb hc])
  have ci : c ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact (travel_strict hb).lt_iff_lt.mp (by rw [travel_zero]; linarith)
    · exact (travel_strict hb).lt_iff_lt.mp (by linarith)
  rw [eq]
  linarith only [travel_strict K (partner_strict hb hk ci),conjugate K hc]

/-- Every interior low time admits at least one choice of high time at which
two symmetric, identically distributed pulses finish strictly on opposite sides. -/
theorem ambiguity (hb : 0 < b) (hk : b < k) (hw : 0 < W) (hmax : W < 2*travel b 1) :
    ∃ R > 0, ∃ x y,
      Solution (W+R) (sandwich b k W R) x ∧ Solution (W+R) (sandwich k b R W) y ∧
      1 < x (W+R) ∧ y (W+R) < 1 := by
  obtain ⟨c,hc,e,he,C,E⟩ := switches hb hw.le hmax.le
  obtain ⟨R,L,U⟩ := exists_between (positive_gap hb hk hw hmax hc C E)
  have H := (travel_strict (hb.trans hk)).monotone hc.1
  rw [travel_zero] at H
  have hr : 0 < R := by linarith
  have T := add_nonneg hw.le hr.le
  obtain ⟨x,hx,_⟩ := well_posed T (middle_admitted hb hk hw.le hr.le).integrable
  obtain ⟨y,hy,_⟩ := well_posed T (edges_admitted hb hk hw.le hr.le).integrable
  exact ⟨R,hr,x,y,hx,hy,(middle hb hk hw.le hr.le hc C hx).2.mpr L,
    lt_of_not_ge (fun h => U.not_ge ((edges hb hk hw.le hr.le he E hy).1.mp h))⟩

#print axioms positive_gap
#print axioms ambiguity
end SaltPulse
